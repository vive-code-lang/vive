import Vive.Values.Check
import Vive.Values.Syntax
import Vive.Values.Reference.Host

open Vive.Values

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected source and rows")
  let program ← IO.ofExcept <| check (← readProgram source)
  let mut prepared : List (String × HostEntry) := []
  for row in (← IO.FS.readFile cases).trim.splitOn "\n" do
    let name :: values := row.splitOn "\t" | throw (IO.userError row)
    let entry ← match prepared.lookup name with
      | some entry => pure entry
      | none => do
        let entry ← IO.ofExcept <| prepareHostEntry program name
        pure entry
    if (prepared.lookup name).isNone then prepared := (name, entry) :: prepared
    let ins ← values.mapM fun v => do
      let some n := v.toNat? | throw (IO.userError v)
      pure (HostInput.word n.toUInt64)
    let mut hi := 128
    let mut lo := 0
    while lo+1 < hi do
      let mid := (hi+lo)/2
      match entry.runObserved ins mid with
      | .ok _ => hi := mid
      | .error "value execution exhausted its instruction fuel" => lo := mid
      | .error s => throw (IO.userError s)
    let .error "value execution exhausted its instruction fuel" := entry.runObserved ins lo | throw (IO.userError row)
    let (result, regions) ← IO.ofExcept <| entry.runObserved ins hi
    unless result.fault.isNone && result.allocationsAttempted == 0 && regions.isEmpty do throw (IO.userError row)
    let words := result.outputs.map fun (n, v) => n ++ "=" ++ toString v
    IO.println <| String.intercalate "\t" ([name, String.intercalate "," values, toString hi, toString result.ok] ++ words)
