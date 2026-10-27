import Vive.Values.Run

open Vive.Values

private def word (s : String) := s.toNat!.toUInt64
private def bytes (s : String) : ByteArray :=
  if s == "-" then {} else ⟨(s.splitOn ",").toArray.map fun b => b.toNat!.toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,rows] := args | throw (IO.userError "expected a source file and case data")
  let prog ← IO.ofExcept (check (← readProgram source))
  let mut n := 0
  for row in (← IO.FS.readFile rows).splitOn "\n" do
    if row.isEmpty then continue
    let [before,i,count,val,ok,next,left,after] := row.splitOn " " | throw (IO.userError row)
    let (result,memory) ← IO.ofExcept (runHostObserved prog "fill"
      [.mutbytes (bytes before),.word (word i),.word (word count),.word (word val)])
    unless result.ok && result.fault.isNone && result.outputs.map Prod.snd == [word ok,word next,word left] &&
        memory.map ByteArray.data == #[(bytes after).data] do throw (IO.userError row)
    n := n+1
  IO.println s!"{n} reference store runs matched"
