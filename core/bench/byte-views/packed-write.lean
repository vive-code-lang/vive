import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s)
  return n

private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨(← (s.splitOn ",").toArray.mapM fun b => do return (← nat b).toUInt8)⟩

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw (IO.userError "expected source and cases")
  let p ← Vive.Compiler.load source
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [name, input, index, value, success, output] := line.splitOn " " | throw (IO.userError line)
    let offset := (← nat index).toUInt64
    let (r, views) ← IO.ofExcept <| runHostObserved p name
      [.mutbytes (← bytes input), .word offset, .word (← nat value).toUInt64]
    let ok := success == "1"
    unless r.ok == ok && r.fault.isNone && r.word == (if ok then some offset else none) &&
        views.map ByteArray.data == #[(← bytes output).data] do
      throw (IO.userError s!"{line}: {repr r}, {views.map ByteArray.data}")
