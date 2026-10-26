import Vive.SourceFiles
import Vive.Native
import Vive.LowLevelRun
import Vive.Values.CLI

open Vive

private def process (path : String) (action : LowLevel.Checked → Frontend.Result String) : IO UInt32 := do
  let doc ← Vive.readSource path
  let result : Frontend.Result String := do
    action (← LowLevel.compileDocument doc)
  match result with
  | .ok out => IO.println out; return 0
  | .error err => IO.eprintln s!"{path}: {err}"; return 1

def main : List String → IO UInt32
  | [path] => do
    if ← Values.CLI.usesFile path then return ← Values.CLI.native path
    process path fun p => do Native.emit p (← LowLevel.checkExecutable p)
  | "reference" :: path :: flags => do
    if ← Values.CLI.usesFile path then return ← Values.CLI.front "run" path flags
    process path fun p => do LowLevel.runProgram p (← LowLevel.RunOptions.parse {} flags)
  | "export" :: path :: proc :: symbol :: flags => do
    if ← Values.CLI.usesFile path then return ← Values.CLI.exportEntry path proc symbol flags
    unless flags.isEmpty do
      IO.eprintln "only typed-storage exports accept --trust-foreign-module"
      return 2
    process path fun p => do Native.emitExport p (← BufferExport.check p proc) symbol
  | _ => do IO.eprintln "usage: nativeC FILE | nativeC reference FILE [flags] | nativeC export FILE PROCEDURE C_SYMBOL [--trust-foreign-module FILE ...]"; return 2
