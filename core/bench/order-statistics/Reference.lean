import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def number (s : String) : IO Nat := s.toNat?.elim (throw (IO.userError s)) pure
private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨← (s.splitOn ",").toArray.mapM fun v => do return (← number v).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [src,cases] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load src
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [entry,op,nth,input,code,ordered] := line.splitOn " " | throw (IO.userError line)
    let keys ← bytes input
    let sortedKeys ← bytes ordered
    let (r,views) ← IO.ofExcept <| runHostObserved p entry
      [.bytes keys,.word (← number op).toUInt64,.word (← number nth).toUInt64,
       .mutbytes ⟨Array.replicate keys.size 0⟩] 4000000
    let want := [("result",(← number code).toUInt64)]
    unless r.ok && r.fault.isNone && r.outputs == want && views.map ByteArray.data == #[keys.data,sortedKeys.data] do
      throw (IO.userError s!"{line}: {repr r}")
