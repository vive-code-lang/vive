import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def word (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError s)
  return n.toUInt64

private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨← (s.splitOn ",").toArray.mapM fun v => do return (← word v).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected program and cases")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let [a,b,first,cap,seed,ok,total,next,last] := row.splitOn " " | throw (IO.userError row)
    let left ← bytes a
    let right ← bytes b
    let inputs := [HostInput.bytes left,.bytes right,.word (← word first),.word (← word cap),.word (← word seed)]
    let expected ← [ok,total,next,last].mapM word
    let (r,m) ← IO.ofExcept (runHostObserved p "observe" inputs)
    unless r.fault.isNone && r.ok && r.outputs.map Prod.snd == expected &&
        m.map ByteArray.data == #[left.data,right.data] do throw (IO.userError row)
    count := count+1
  IO.println s!"Core matched {count} success and refusal prefixes"
