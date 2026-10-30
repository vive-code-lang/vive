import Vive.SourceFiles
import Vive.Native
import Vive.LowLevelRun
import Vive.Values.CLI.LocalExports
import Vive.Values.CLI.TableExports

open Vive

private def process (path : String) (sources : Values.SourceTexts)
    (action : LowLevel.Checked → Frontend.Result String) : IO UInt32 := do
  let doc ← readSource path sources
  let result : Frontend.Result String := do
    action (← LowLevel.compileDocument doc)
  match result with
  | .ok out => IO.println out; return 0
  | .error err => IO.eprintln s!"{path}: {err}"; return 1

private def withExports (path : String) (flags : List String)
    (write : (String → String → Frontend.Result String) → IO Unit) (shareTables := false) : IO UInt32 := do
  try
    let input ← Values.readInput path
    if input.usesStorage then
      write (← Values.CLI.exporter input.texts flags shareTables)
    else
      unless flags.isEmpty do
        IO.eprintln s!"{path}: add `import storage` to use --trust-foreign-module, or omit the flag and its path for a low-level export"
        return 2
      let atPath := fun (msg : String) => s!"{path}: {msg}"
      let p ← IO.ofExcept <| (LowLevel.compileDocument (← readSource path input.texts)).mapError atPath
      write fun proc symbol => (do Native.emitExport p (← BufferExport.check p proc) symbol).mapError atPath
    return 0
  catch e => IO.eprintln (toString e); return 1

private def exportMany (path : String) (out : System.FilePath) (args : List String) : IO UInt32 := do
  let (entries, flags) := args.span (!·.startsWith "--")
  let .ok pairs := Values.CLI.exportPairs entries | IO.eprintln "expected PROCEDURE C_SYMBOL pairs"; return 2
  if pairs.isEmpty then IO.eprintln "expected at least one export"; return 2
  let filenames := pairs.map fun (_, symbol) => symbol.toLower
  unless filenames.eraseDups.length == filenames.length do
    IO.eprintln "export filenames must be distinct ignoring case"; return 2
  withExports path flags (shareTables := pairs.length > 1) fun emit => do
    let jobs := pairs.map fun (proc, symbol) =>
      (out / (symbol ++ ".c"), Task.spawn (fun _ => emit proc symbol))
    let units ← jobs.mapM fun (file, task) => do
      return (file, ← IO.ofExcept task.get)
    IO.FS.createDirAll out
    for (file, code) in units do IO.FS.writeFile file (code ++ "\n")

def main : List String → IO UInt32
  | "export-local" :: args => Values.CLI.exportLocal args
  | [path] => do
    let input ← Values.readInput path
    if input.usesStorage then return ← Values.CLI.native input.texts
    process path input.texts fun p => do Native.emit p (← LowLevel.checkExecutable p)
  | ["tables", path] => do
    let input ← Values.readInput path
    Values.CLI.withCheckedProgram input.texts Values.CLI.tableRows
  | "reference" :: path :: flags => do
    let input ← Values.readInput path
    if input.usesStorage then return ← Values.CLI.front "run" input.texts flags
    process path input.texts fun p => do LowLevel.runProgram p (← LowLevel.RunOptions.parse {} flags)
  | "export" :: path :: proc :: symbol :: flags => do
    withExports path flags fun emit => do IO.println (← IO.ofExcept <| emit proc symbol)
  | "export-many" :: path :: out :: args => exportMany path out args
  | _ => do IO.eprintln "usage: nativeC FILE | nativeC tables FILE | nativeC reference FILE [flags] | nativeC export FILE PROCEDURE C_SYMBOL [flags] | nativeC export-many FILE OUT_DIR (PROCEDURE C_SYMBOL)... [flags] | nativeC export-local [--host-prototypes] [--inline-root C_SYMBOL]... FILE (PROCEDURE C_SYMBOL)... [flags] [--from FILE ...]"; return 2
