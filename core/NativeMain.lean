import Vive.SourceFiles
import Vive.Native
import Vive.LowLevelRun

open Vive

private def process (path : String) (reference : Option (List String)) : IO UInt32 := do
  let doc ← Vive.readSource path
  let result : Frontend.Result String := do
    let p ← LowLevel.compileDocument doc
    match reference with
    | none => Native.emit p (← LowLevel.checkExecutable p)
    | some flags => LowLevel.runProgram p (← LowLevel.RunOptions.parse {} flags)
  match result with
  | .ok out => IO.println out; return 0
  | .error err => IO.eprintln s!"{path}: {err}"; return 1

def main : List String → IO UInt32
  | [path] => process path none
  | "reference" :: path :: flags => process path (some flags)
  | _ => do IO.eprintln "usage: nativeC FILE | nativeC reference FILE [flags]"; return 2
