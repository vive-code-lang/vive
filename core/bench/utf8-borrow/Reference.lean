import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat :=
  IO.ofExcept (s.toNat?.elim (.error s!"invalid integer {s}") Except.ok)

def main (args : List String) : IO Unit := do
  let [source,scanCases,viewCases] := args | throw (IO.userError "expected source, scan and view Rust controls")
  let p ← Vive.Compiler.load source
  let mut scans := 0
  let mut views := 0
  for (name,path) in [("borrowed_scan",scanCases),("borrowed_views",viewCases)] do
    for line in (← IO.FS.readFile path).trim.splitOn "\n" do
      let values ← (line.splitOn " ").mapM number
      let (raw, inputs, ok, answer) ← (do
        if name == "borrowed_scan" then
          let code :: _mask :: raw := values | throw (IO.userError "invalid Rust scan row")
          pure (raw,[],true,code)
        else
          let lo :: hi :: mid :: index :: valid :: result :: raw := values
            | throw (IO.userError "invalid Rust range row")
          pure (raw,[lo,hi,mid,index],valid==1,result) : IO (List Nat × List Nat × Bool × Nat))
      let bytes : ByteArray := ⟨(raw.map Nat.toUInt8).toArray⟩
      let (result,memory) ← IO.ofExcept (runHostObserved p name
        (.bytes bytes :: inputs.map (fun n => HostInput.word n.toUInt64)) 250000 {denyAttempt:=some 0})
      unless result.ok == ok && result.word == (if ok then some answer.toUInt64 else none) &&
          result.fault.isNone && result.allocationsAttempted == 0 && result.ownersCreated == 0 &&
          result.elementsHeld == 0 && memory.map ByteArray.data == #[bytes.data] do
        throw (IO.userError s!"{name} {values} {repr result}")
      if name == "borrowed_scan" then scans := scans+1 else views := views+1
  IO.println s!"{scans} raw validation and {views} raw range Reference results, zero allocations"
