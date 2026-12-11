import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def words (s : String) := s.toNat!.toUInt64
private def bytes (s : String) : ByteArray :=
  if s == "-" then {} else ⟨(s.splitOn ",").toArray.map fun n => n.toNat!.toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,rows] := args | throw (IO.userError "expected source and cases")
  let program ← Vive.Compiler.load source
  let mut entries : Std.HashMap String HostEntry := {}
  let mut count := 0
  for row in (← IO.FS.readFile rows).splitOn "\n" do
    if row.isEmpty then continue
    let [name,before,mode,value,expected,after] := row.splitOn " " | throw (IO.userError row)
    let entry ← match entries[name]? with
      | some entry => pure entry
      | none =>
        let entry ← IO.ofExcept (prepareHostEntry program name)
        entries := entries.insert name entry
        pure entry
    let first :: _ := entry.proc.decl.args | throw (IO.userError "expected a byte view")
    let view := if first.ty == .bytes then HostInput.bytes else HostInput.mutbytes
    let inputs := [view (bytes before),.word (words mode),.word (words value)]
    let (result,memory) ← IO.ofExcept (entry.runObserved inputs)
    let outs := if expected == "-" then [] else [words expected]
    unless result.fault.isNone && result.ok == !outs.isEmpty && result.outputs.map Prod.snd == outs &&
        memory.map ByteArray.data == #[(bytes after).data] do throw (IO.userError row)
    count := count+1
  IO.println s!"Core matched {count} complete result and byte-region frames"
