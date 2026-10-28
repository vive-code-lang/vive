import Vive.Values.Check
import Vive.Values.Reference.Host
import Vive.Values.Syntax

open Vive.Values

def main (args : List String) : IO Unit := do
  let [source] := args | throw (IO.userError "expected the slice probe source")
  let program ← IO.ofExcept <| check (← readProgram source)
  let probe ← IO.ofExcept <| prepareHostEntry program "probe"
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let words := (line.trim.splitOn " ").map fun s => HostInput.word s.toNat!.toUInt64
    let (report, _) ← IO.ofExcept <| probe.runObserved words
    match ← IO.ofExcept report.returned with
    | (true, some word) => output.putStrLn (toString word)
    | (false, none) => output.putStrLn "err"
    | _ => throw (IO.userError "unexpected slice probe result")
