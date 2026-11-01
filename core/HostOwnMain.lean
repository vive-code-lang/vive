import Vive.Compiler.Declarations
import Vive.Values.HostOwnedExport

open Vive.Values

private def grants (p : Program) (source : String) : Result (List HostOwned.Grant) := do
  let mut result := []
  for line in source.splitOn "\n" do
    let words := (line.split Char.isWhitespace).filter (· != "")
    if words.isEmpty then continue
    let [name, origin, rustType, size, alignment, dropSymbol] := words
      | throw "host metadata requires NAME ORIGIN RUST_TYPE SIZE ALIGNMENT DROP_SYMBOL"
    let some size := size.toNat? | throw "invalid Rust size"
    let some alignment := alignment.toNat? | throw "invalid Rust alignment"
    unless p.records.any (fun r => r.name == name && r.origin == origin) do
      throw s!"'{name}': metadata origin differs from its canonical declaring module"
    result := result ++ [⟨name, origin, ⟨rustType, size, alignment, dropSymbol⟩⟩]
  return result

def main : List String → IO UInt32
  | [source, config, metadata, output] => do
    try
      let some (parsed, _) ← IO.ofExcept (Vive.Compiler.storageDeclarations (← Vive.Source.load source)) |
        throw <| IO.userError "owning host entries require typed storage declarations"
      let p := parsed.program
      let gs ← IO.ofExcept <| grants p (← IO.FS.readFile metadata)
      let p ← IO.ofExcept <| HostOwned.bind p gs >>= check
      let units ← IO.ofExcept <| Native.HostOwning.bundle p (← IO.FS.readFile config)
      IO.FS.createDirAll output
      for (file, text) in units do IO.FS.writeFile (System.FilePath.mk output / file) (text ++ "\n")
      return (0 : UInt32)
    catch e =>
      IO.eprintln (toString e)
      return (1 : UInt32)
  | _ => do
    IO.eprintln "usage: nativeOwn SOURCE API HOST_METADATA OUTPUT"
    return (2 : UInt32)
