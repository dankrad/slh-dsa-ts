import CoreJS.Eval
import Generated.DistAst
import PublicJS.Eval
import Generated.PublicDistAst
import Wasm.SlhDsaModule
import Wasm.Encode

/-!
# CoreJS & PublicJS/Wasm vs. Node/V8 Differential Test Runner

Executes:
1. Compiled `dist/{params,primitives,core}.js` AST (`Generated.DistAst.distProgram`) through
   Lean's `CoreJS` interpreter, and
2. Compiled `dist/{params,index}.js` AST (`Generated.PublicDistAst.publicDistProgram`) +
   encoded `slhDsaModule` Wasm bytes through Lean's stateful `PublicJS` + `Wasm.Decode` +
   `Wasm.Eval` interpreter (covering boot, binary decoding, `getParameters`, all validation/error
   paths, `streamMessage`, and decoded-Wasm `slh_prfmsg_*` / `slh_hmsg_*` / `slh_zero_scratch`
   exports),
printing deterministic hex/JSON outputs to stdout for byte-for-byte comparison with live
Node/V8 execution.
-/

open CoreJS Generated.DistAst PublicJS Generated.PublicDistAst Wasm.SlhDsaModule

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

private def pRun (genv : PEnv) (fuel : Nat) (fn : String) (args : List PVal) (st : PubState) :
    IO PExprRes := do
  match evalPCall publicDistProgram genv fuel fn args st with
  | .ok res => pure res
  | .error e => throw (IO.userError s!"PublicJS error in {fn}: {repr e}")

private def pFormatRes : PExprRes → String × PubState
  | .val (.bytes bs) st => (bytesToHex bs, st)
  | .val (.bool b) st => (if b then "true" else "false", st)
  | .val (.str s) st => (s, st)
  | .val .undef st => ("undefined", st)
  | .val _ st => ("<other>", st)
  | .thrown .typeError msg st => ("TypeError:" ++ msg, st)
  | .thrown .rangeError msg st => ("RangeError:" ++ msg, st)

private def writeMemAt (mem : Wasm.Mem) (addr : Nat) (bs : List (BitVec 8)) : Wasm.Mem :=
  bs.foldl (fun (acc : Wasm.Mem × Nat) b =>
    let (m, i) := acc
    if h : i < m.size then (m.set i b h, i + 1) else (m, i + 1)) (mem, addr) |>.1

private def readMemRange (mem : Wasm.Mem) (addr len : Nat) : List (BitVec 8) :=
  (List.range len).map fun i => mem[addr + i]?.getD 0#8

private def runWasmExport (mod : Wasm.Module) (fuel : Nat) (name : String) (args : List Wasm.Val)
    (mem : Wasm.Mem) : IO (List Wasm.Val × Wasm.Mem) := do
  match Wasm.evalExport mod fuel name args mem with
  | .ok (res, mem', _) => pure (res, mem')
  | .error e => throw (IO.userError s!"Wasm export {name} failed: {repr e}")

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
  -- 1. All 12 parameter sets (CoreJS)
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

  -- 5. Stateful PublicJS + decoded-Wasm differential suite (dist/params.js + dist/index.js)
  let wasmBytes : List (BitVec 8) :=
    (Wasm.Encode.encodeModule Wasm.SlhDsaModule.slhDsaModule).map UInt8.toBitVec
  let (pGenv, st0) ← match bootPublicProgram publicDistProgram 10000 wasmBytes [] with
    | .ok pair => pure pair
    | .error e => throw (IO.userError s!"bootPublicProgram failed: {repr e}")
  let decodedMod ← match st0.wasmMod with
    | some m => pure m
    | none => throw (IO.userError "bootPublicProgram did not decode Wasm module")
  IO.println s!"pub:wasm:funcs={decodedMod.funcs.length},exports={decodedMod.exports.length},mem={st0.wasmMem.size}"
  let mut st := st0
  let pFuel := 100000
  -- 5a. getParameters for all 12 parameter sets + unknown parameter RangeError
  for pname in ["SLH-DSA-SHA2-128s", "SLH-DSA-SHA2-128f", "SLH-DSA-SHA2-192s", "SLH-DSA-SHA2-192f",
                "SLH-DSA-SHA2-256s", "SLH-DSA-SHA2-256f", "SLH-DSA-SHAKE-128s", "SLH-DSA-SHAKE-128f",
                "SLH-DSA-SHAKE-192s", "SLH-DSA-SHAKE-192f", "SLH-DSA-SHAKE-256s", "SLH-DSA-SHAKE-256f"] do
    let r ← pRun pGenv pFuel "getParameters" [.str pname] st
    match r with
    | .val (.obj fvs) st' =>
        st := st'
        let getN (k : String) : String := match pObjGet fvs k with
          | some (.num f) => match Float64.toIntExact f with | some z => s!"{z}" | none => "?"
          | _ => "?"
        IO.println s!"pub:param:{pname}={getN "n"},{getN "h"},{getN "d"},{getN "hp"},{getN "secretKeyBytes"},{getN "publicKeyBytes"},{getN "signatureBytes"}"
    | _ => throw (IO.userError s!"pub:param:{pname} unexpected result")
  let (sUnk, st') := pFormatRes (← pRun pGenv pFuel "getParameters" [.str "SLH-DSA-UNKNOWN"] st)
  st := st'
  IO.println s!"pub:getParameters:unknown={sUnk}"

  -- 5b. Validation, error, and rejection paths through PublicJS
  let msgShort := mkBytes 37 55
  let ctxSample := mkBytes 19 66
  let skDummy := mkBytes 64 12
  let pkDummy := mkBytes 32 13
  let sigDummy := mkBytes 17088 14

  let (sKgBadSeed, st') := pFormatRes (← pRun pGenv pFuel "keygenInternal"
    [.str "SLH-DSA-SHA2-128f", .bytes (mkBytes 15 1), .bytes (mkBytes 16 2), .bytes (mkBytes 16 3)] st)
  st := st'
  IO.println s!"pub:keygenInternal:badSeed={sKgBadSeed}"

  let (sSignBadCtx, st') := pFormatRes (← pRun pGenv pFuel "sign"
    [.str "SLH-DSA-SHA2-128f", .bytes msgShort, .bytes skDummy, .obj [("context", .bytes (mkBytes 256 1))]] st)
  st := st'
  IO.println s!"pub:sign:badCtx={sSignBadCtx}"

  let (sSignBadSk, st') := pFormatRes (← pRun pGenv pFuel "sign"
    [.str "SLH-DSA-SHA2-128f", .bytes msgShort, .bytes (mkBytes 32 1), .obj []] st)
  st := st'
  IO.println s!"pub:sign:badSk={sSignBadSk}"

  let (sSignBadType, st') := pFormatRes (← pRun pGenv pFuel "sign"
    [.str "SLH-DSA-SHA2-128f", pNumOfNat 42, .bytes skDummy, .obj []] st)
  st := st'
  IO.println s!"pub:sign:badType={sSignBadType}"

  let (sVerBadLen, st') := pFormatRes (← pRun pGenv pFuel "verifyInternal"
    [.str "SLH-DSA-SHA2-128f", .bytes msgShort, .bytes (mkBytes 100 1), .bytes pkDummy] st)
  st := st'
  IO.println s!"pub:verifyInternal:badLen={sVerBadLen}"

  let (sVerBadCtx, st') := pFormatRes (← pRun pGenv pFuel "verify"
    [.str "SLH-DSA-SHA2-128f", .bytes msgShort, .bytes sigDummy, .bytes pkDummy, .bytes (mkBytes 256 1)] st)
  st := st'
  IO.println s!"pub:verify:badCtx={sVerBadCtx}"

  let (sVerBadType, st') := pFormatRes (← pRun pGenv pFuel "verify"
    [.str "SLH-DSA-SHA2-128f", pNumOfNat 42, .bytes sigDummy, .bytes pkDummy, .bytes ctxSample] st)
  st := st'
  IO.println s!"pub:verify:badType={sVerBadType}"

  -- 5c. Decoded-Wasm streaming PRFmsg + Hmsg + PublicJS streamMessage + slh_zero_scratch
  let chunk1 := mkBytes 200 88
  let chunk2 := mkBytes 150 99
  let fullMsg := chunk1 ++ chunk2
  let cases : List (String × Nat × Nat × Nat × Nat) := [
    ("sha2-128f-raw",  1, 16, 34, 0),
    ("sha2-128f-ctx",  1, 16, 34, 1),
    ("sha2-256f-ctx",  5, 32, 49, 1),
    ("shake-128f-ctx", 7, 16, 34, 1)
  ]
  for (label, pid, n, mLen, useCtx) in cases do
    let sk := mkBytes (4 * n) (20 + pid)
    let rand := mkBytes n (40 + pid)
    let ctx := if useCtx == 1 then ctxSample else []
    let mut mem := writeMemAt st.wasmMem IO_SK sk
    mem := writeMemAt mem IO_RAND rand
    mem := writeMemAt mem IO_CTX ctx
    -- PRFmsg via two explicit slh_stream_update chunks (200B + 150B spanning 64/128/136B blocks)
    let (_, mem1) ← runWasmExport decodedMod pFuel "slh_prfmsg_init"
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 IO_SK), .i32 (BitVec.ofNat 32 IO_RAND),
       .i32 (BitVec.ofNat 32 IO_CTX), .i32 (BitVec.ofNat 32 ctx.length), .i32 (BitVec.ofNat 32 useCtx)] mem
    let mem1a := writeMemAt mem1 IO_CHUNK chunk1
    let (_, mem1b) ← runWasmExport decodedMod pFuel "slh_stream_update"
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 IO_CHUNK), .i32 (BitVec.ofNat 32 chunk1.length)] mem1a
    let mem1c := writeMemAt mem1b IO_CHUNK chunk2
    let (_, mem1d) ← runWasmExport decodedMod pFuel "slh_stream_update"
      [.i32 (BitVec.ofNat 32 pid), .i32 (BitVec.ofNat 32 IO_CHUNK), .i32 (BitVec.ofNat 32 chunk2.length)] mem1c
    let (_, mem2) ← runWasmExport decodedMod pFuel "slh_prfmsg_final"
      [.i32 (BitVec.ofNat 32 pid)] mem1d
    let rBytes := readMemRange mem2 ADDR_SLH_R n
    -- Hmsg using saved R and PublicJS streamMessage on the full 350B message
    let (_, mem3) ← runWasmExport decodedMod pFuel "slh_hmsg_init"
      [.i32 (BitVec.ofNat 32 pid), .i32 0#32, .i32 (BitVec.ofNat 32 IO_SK),
       .i32 (BitVec.ofNat 32 IO_CTX), .i32 (BitVec.ofNat 32 ctx.length),
       .i32 (BitVec.ofNat 32 useCtx), .i32 1#32] mem2
    let stStream := { st with wasmMem := mem3 }
    let (_, stAfterStream) := pFormatRes (← pRun pGenv pFuel "streamMessage" [pNumOfNat pid, .bytes fullMsg] stStream)
    let (_, mem4) ← runWasmExport decodedMod pFuel "slh_hmsg_final"
      [.i32 (BitVec.ofNat 32 pid)] stAfterStream.wasmMem
    let digBytes := readMemRange mem4 ADDR_SLH_DIGEST mLen
    -- Zero scratch and confirm both R and DIGEST are wiped to all zeros
    let (_, mem5) ← runWasmExport decodedMod pFuel "slh_zero_scratch" [] mem4
    let rWiped := (readMemRange mem5 ADDR_SLH_R n).all (· == 0#8)
    let digWiped := (readMemRange mem5 ADDR_SLH_DIGEST mLen).all (· == 0#8)
    st := { stAfterStream with wasmMem := mem5 }
    IO.println s!"pub:stream:{label}:R={bytesToHex rBytes}"
    IO.println s!"pub:stream:{label}:Hmsg={bytesToHex digBytes}"
    IO.println s!"pub:stream:{label}:wiped={rWiped && digWiped}"
