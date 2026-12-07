import CoreJS.Eval
import Generated.DistAst

/-!
# CoreJS vs. Node/V8 Differential Test Runner

Executes compiled `dist/*.js` AST (`Generated.DistAst.distProgram`) through Lean's
`CoreJS.evalConsts` and `CoreJS.evalCall`, printing deterministic hex/JSON outputs
to stdout for byte-for-byte comparison with live Node/V8 execution of `dist/*.js`.
-/

open CoreJS Generated.DistAst

private def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))

private def bytesToHex (bs : List (BitVec 8)) : String :=
  String.ofList (bs.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)])

private def mkBytes (n : Nat) (seed : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => BitVec.ofNat 8 ((i * 37 + seed) % 256)

private def evalHex (globals : Env) (fuel : Nat) (fn : String) (args : List JSVal) : IO String := do
  match evalCall distProgram globals fuel fn args with
  | .ok (.bytes bs) => pure (bytesToHex bs)
  | .ok (.bool b) => pure (if b then "true" else "false")
  | .ok .null => pure "null"
  | .ok (.num f) =>
      match Float64.toIntExact f with
      | some z => pure s!"{z}"
      | none => pure "non-int-float"
  | .ok (.big z) => pure s!"{z}n"
  | .ok (.arr xs) =>
      let parts := xs.map fun v => match v with
        | .num f => match Float64.toIntExact f with | some z => s!"{z}" | none => "?"
        | _ => "?"
      pure ("[" ++ String.intercalate "," parts ++ "]")
  | .ok _ => pure "<other>"
  | .error e => throw (IO.userError s!"CoreJS error in {fn}: {repr e}")

def main : IO Unit := do
  let fuel := 2000000
  let globals ← match evalConsts distProgram 10000 with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"evalConsts failed: {repr e}")
  let prims ← match envLookup globals "VERIFIED_PRIMITIVES" with
    | some v => pure v
    | none => throw (IO.userError "VERIFIED_PRIMITIVES missing")
  let pSha2 ← match envLookup globals "SLH_DSA_SHA2_128F" with
    | some v => pure v
    | none => throw (IO.userError "SLH_DSA_SHA2_128F missing")
  let pShake ← match envLookup globals "SLH_DSA_SHAKE_128F" with
    | some v => pure v
    | none => throw (IO.userError "SLH_DSA_SHAKE_128F missing")
  let pSha256 ← match envLookup globals "SLH_DSA_SHA2_256F" with
    | some v => pure v
    | none => throw (IO.userError "SLH_DSA_SHA2_256F missing")
  -- 1. All 12 parameter sets
  for pname in ["SLH_DSA_SHA2_128S", "SLH_DSA_SHA2_128F", "SLH_DSA_SHA2_192S", "SLH_DSA_SHA2_192F",
                "SLH_DSA_SHA2_256S", "SLH_DSA_SHA2_256F", "SLH_DSA_SHAKE_128S", "SLH_DSA_SHAKE_128F",
                "SLH_DSA_SHAKE_192S", "SLH_DSA_SHAKE_192F", "SLH_DSA_SHAKE_256S", "SLH_DSA_SHAKE_256F"] do
    match envLookup globals pname with
    | some (.obj fvs) =>
      let getN (k : String) : String := match objGet fvs k with
        | some (.num f) => match Float64.toIntExact f with | some z => s!"{z}" | none => "?"
        | _ => "?"
      IO.println s!"param:{pname}={getN "n"},{getN "h"},{getN "d"},{getN "hp"},{getN "len1"},{getN "len2"},{getN "len"},{getN "mdBytes"},{getN "treeBytes"},{getN "leafBytes"},{getN "signatureBytes"}"
    | _ => throw (IO.userError s!"param {pname} missing")
  -- 2. Cryptographic primitives across block/padding boundaries
  for len in [0, 55, 56, 64, 111, 112, 135, 136] do
    let msg := JSVal.bytes (mkBytes len 11)
    IO.println s!"sha256:{len}={← evalHex globals fuel "sha256Core" [msg]}"
    IO.println s!"sha512:{len}={← evalHex globals fuel "sha512Core" [msg]}"
  for len in [0, 1, 135, 136, 137] do
    let msg := JSVal.bytes (mkBytes len 11)
    IO.println s!"shake256:{len}={← evalHex globals fuel "shake256Core" [msg, jsNumOfNat 48]}"
  for klen in [0, 64, 65, 128, 129] do
    let key := JSVal.bytes (mkBytes klen 23)
    let msg := JSVal.bytes (mkBytes 32 41)
    IO.println s!"hmac256:{klen}={← evalHex globals fuel "hmacSha256Core" [key, msg]}"
    IO.println s!"hmac512:{klen}={← evalHex globals fuel "hmacSha512Core" [key, msg]}"
  -- 3. bytesEqualCore
  let bA := JSVal.bytes (mkBytes 32 7)
  let bB := JSVal.bytes (mkBytes 32 7)
  let bC := JSVal.bytes (mkBytes 32 8)
  let bD := JSVal.bytes (mkBytes 31 7)
  IO.println s!"eq:same={← evalHex globals fuel "bytesEqualCore" [bA, bB]}"
  IO.println s!"eq:diff={← evalHex globals fuel "bytesEqualCore" [bA, bC]}"
  IO.println s!"eq:len={← evalHex globals fuel "bytesEqualCore" [bA, bD]}"
  -- 4. Core SLH-DSA helpers, hashes, WOTS chain, FORS tree, Merkle climb, and top-level guards
  let sk16 := JSVal.bytes (mkBytes 16 1)
  let prf16 := JSVal.bytes (mkBytes 16 2)
  let pk16 := JSVal.bytes (mkBytes 16 3)
  let msg16 := JSVal.bytes (mkBytes 16 4)
  let sk32 := JSVal.bytes (mkBytes 32 5)
  let pk32 := JSVal.bytes (mkBytes 32 6)
  let msg32 := JSVal.bytes (mkBytes 32 7)
  let adrs0 ← match evalCall distProgram globals fuel "zeroAdrs" [] with
    | .ok v => pure v | .error e => throw (IO.userError s!"zeroAdrs: {repr e}")
  let adrs1 ← match evalCall distProgram globals fuel "withLayerTree" [jsNumOfNat 3, .big 0x123456789abc] with
    | .ok v => pure v | .error e => throw (IO.userError s!"withLayerTree: {repr e}")
  IO.println s!"toByteBig={← evalHex globals fuel "toByteBig" [.big 0x123456789abcdef0, jsNumOfNat 12]}"
  IO.println s!"toInt={← evalHex globals fuel "toInt" [JSVal.bytes (mkBytes 8 19)]}"
  IO.println s!"base2b={← evalHex globals fuel "base2b" [msg16, jsNumOfNat 6, jsNumOfNat 10]}"
  IO.println s!"wotsDigits:128f={← evalHex globals fuel "wotsDigits" [pSha2, msg16]}"
  IO.println s!"encodeAdrs={← evalHex globals fuel "encodeAdrs" [adrs1]}"
  IO.println s!"encodeAdrsC={← evalHex globals fuel "encodeAdrsCompressed" [adrs1]}"
  IO.println s!"hashF:sha2={← evalHex globals fuel "hashF" [prims, pSha2, pk16, adrs1, msg16]}"
  IO.println s!"hashF:shake={← evalHex globals fuel "hashF" [prims, pShake, pk16, adrs1, msg16]}"
  IO.println s!"hashH:sha256f={← evalHex globals fuel "hashH" [prims, pSha256, pk32, adrs1, JSVal.bytes (mkBytes 64 9)]}"
  IO.println s!"hashT:sha2={← evalHex globals fuel "hashT" [prims, pSha2, pk16, adrs1, JSVal.bytes (mkBytes 64 13)]}"
  IO.println s!"hashPRF:sha2={← evalHex globals fuel "hashPRF" [prims, pSha2, pk16, sk16, adrs1]}"
  IO.println s!"hashPRFmsg:sha2={← evalHex globals fuel "hashPRFmsg" [prims, pSha2, prf16, pk16, msg32]}"
  IO.println s!"hashHmsg:sha2={← evalHex globals fuel "hashHmsg" [prims, pSha2, sk16, pk16, prf16, msg32]}"
  IO.println s!"hashHmsg:shake={← evalHex globals fuel "hashHmsg" [prims, pShake, sk16, pk16, prf16, msg32]}"
  IO.println s!"hashHmsg:sha256f={← evalHex globals fuel "hashHmsg" [prims, pSha256, sk32, pk32, msg32, msg32]}"
  IO.println s!"chain:sha2={← evalHex globals fuel "chain" [prims, pSha2, msg16, jsNumOfNat 2, jsNumOfNat 5, pk16, adrs0]}"
  IO.println s!"chain:shake={← evalHex globals fuel "chain" [prims, pShake, msg16, jsNumOfNat 1, jsNumOfNat 3, pk16, adrs0]}"
  IO.println s!"forsNode:sha2={← evalHex globals fuel "forsNode" [prims, pSha2, sk16, jsNumOfNat 3, jsNumOfNat 2, pk16, adrs0]}"
  IO.println s!"climb:sha2={← evalHex globals fuel "climb" [prims, pSha2, msg16, jsNumOfNat 5, jsNumOfNat 5, JSVal.bytes (mkBytes 32 31), jsNumOfNat 2, pk16, adrs0]}"
  IO.println s!"signCore:badCtx={← evalHex globals fuel "signCore" [prims, pSha2, msg16, JSVal.bytes (mkBytes 256 1), JSVal.bytes (mkBytes 64 2), pk16]}"
  IO.println s!"verifyCore:badCtx={← evalHex globals fuel "verifyCore" [prims, pSha2, msg16, msg16, JSVal.bytes (mkBytes 256 1), JSVal.bytes (mkBytes 32 2)]}"
  IO.println s!"verifyInternal:badLen={← evalHex globals fuel "verifyInternalCore" [prims, pSha2, msg16, msg16, JSVal.bytes (mkBytes 32 2)]}"

