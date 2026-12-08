import Wasm.Encode
import Wasm.SlhDsaModule

private partial def renderRows : List UInt8 → List String
  | [] => []
  | bs =>
    let row := bs.take 16
    let line := "  " ++ String.intercalate ", " (row.map fun b => toString b.toNat) ++ ","
    line :: renderRows (bs.drop 16)

def renderTs (bytes : List UInt8) : String :=
  let chunks := renderRows bytes
  "// Auto-generated from formal/Wasm/SlhDsaModule.lean by wasm_emit.\n" ++
  "// Do not edit manually; re-run `npm run proof:wasm-emit` after editing Wasm/SlhDsaModule.lean.\n\n" ++
  "export const SLH_DSA_WASM_BYTES = new Uint8Array([\n" ++
  String.intercalate "\n" chunks ++ "\n]);\n"

def main (args : List String) : IO UInt32 := do
  let bytes := Wasm.Encode.encodeModule Wasm.SlhDsaModule.slhDsaModule
  let expected := renderTs bytes
  let outPath : System.FilePath := "../src/slh-dsa-wasm-bytes.ts"
  match args with
  | ["--check"] =>
    let actual ← IO.FS.readFile outPath
    if actual == expected then
      IO.println s!"Wasm binary freshness check passed ({bytes.length} bytes)"
      return 0
    else
      IO.eprintln s!"Wasm binary out of date: {outPath} does not match Wasm.SlhDsaModule.slhDsaModule"
      return 1
  | ["--write"] | [] =>
    IO.FS.writeFile outPath expected
    IO.println s!"Wrote {outPath} ({bytes.length} bytes)"
    return 0
  | _ =>
    IO.eprintln "Usage: wasm_emit [--write | --check]"
    return 1
