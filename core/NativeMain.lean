import Vive.Native
import Vive.LowLevelRun

open Vive

def main (args : List String) : IO UInt32 := do
  let (path, action) ← match args with
    | [path] => pure (path, Native.compile)
    | "reference" :: path :: flags => pure (path, fun src => do
        let p ← StandardFrontend.compile src
        LowLevel.runProgram p (← LowLevel.RunOptions.parse {} flags))
    | _ => IO.eprintln "usage: nativeC FILE | nativeC reference FILE [flags]"; return 2
  match action (← IO.FS.readFile path) with
  | .ok out => IO.println out; return 0
  | .error err => IO.eprintln s!"{path}: {err}"; return 1
