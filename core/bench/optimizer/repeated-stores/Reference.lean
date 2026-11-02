import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def word (s : String) := s.toNat!.toUInt64
private def bytes (s : String) : ByteArray :=
  if s == "-" then {} else ⟨(s.splitOn ",").toArray.map fun b => b.toNat!.toUInt8⟩

private def checkRows (source rows : String) : IO Unit := do
  let prog ← Vive.Compiler.load source
  let entry := prepareHostEntry prog "fill"
  let mut n := 0
  for row in (← IO.FS.readFile rows).splitOn "\n" do
    if row.isEmpty then continue
    let [before,i,count,val,ok,next,left,after] := row.splitOn " " | throw (IO.userError row)
    let (result,memory) ← IO.ofExcept <| do
      (← entry).runObserved [.mutbytes (bytes before),.word (word i),.word (word count),.word (word val)]
    unless result.ok && result.fault.isNone && result.outputs.map Prod.snd == [word ok,word next,word left] &&
        memory.map ByteArray.data == #[(bytes after).data] do throw (IO.userError row)
    n := n+1
  IO.println s!"{n} reference store runs matched"

def main : List String → IO Unit
  | source :: rows :: rest => do
    checkRows source rows
    unless rest.isEmpty do main rest
  | _ => throw (IO.userError "expected a source file and case data")
