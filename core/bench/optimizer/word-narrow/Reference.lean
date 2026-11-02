import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def word (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError s)
  return n.toUInt64

private def readBytes (text : String) : IO ByteArray := do
  if text == "-" then return ⟨#[]⟩
  return ⟨← (text.splitOn ",").toArray.mapM fun s => do return (← word s).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected a program and cases")
  let p ← Vive.Compiler.load source
  let mut count := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let [name,bytes,seed,mode,result] := row.splitOn " " | throw (IO.userError row)
    let data ← readBytes bytes
    let expected ← if result == "-" then pure [] else do pure [← word result]
    let inputs := [HostInput.bytes data,.word (← word seed),.word (← word mode)]
    let (r,m) ← IO.ofExcept (runHostObserved p name inputs)
    unless r.fault.isNone && r.ok == !expected.isEmpty && r.outputs.map Prod.snd == expected &&
        m.map ByteArray.data == #[data.data] do throw (IO.userError row)
    count := count + 1
  IO.println s!"Core matched {count} word cases and input views"
