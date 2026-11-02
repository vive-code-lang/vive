import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s)
  return n

private def bytes (s : String) : IO ByteArray := do
  if s == "-" then return ⟨#[]⟩
  return ⟨← (s.splitOn ",").toArray.mapM fun b => do return (← nat b).toUInt8⟩

private def checkCases (source cases : String) : IO Unit := do
  let p ← Vive.Compiler.load source
  let mut calls := 0
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let [name,data,start,count,outputs,after] := line.splitOn " " | throw (IO.userError line)
    let data ← bytes data
    let view := if name == "write_first" || name == "md5_init" then HostInput.mutbytes data else HostInput.bytes data
    let start ← nat start
    let count ← nat count
    let inputs := if name == "projected_header" then [view,.word start.toUInt64,.word count.toUInt64] else [view]
    let expected ← if outputs == "-" then pure [] else (outputs.splitOn ",").mapM fun w => do return (← nat w).toUInt64
    let (r,mem) ← IO.ofExcept (runHostObserved p name inputs)
    unless r.fault.isNone && r.ok == !expected.isEmpty && r.outputs.map Prod.snd == expected &&
        r.allocationsAttempted == 0 && mem.map ByteArray.data == #[(← bytes after).data] do
      throw (IO.userError s!"{line}: {repr r}, external memory {mem.map ByteArray.data}")
    calls := calls+1
  IO.println s!"{calls} Core executions matched"

def main (args : List String) : IO Unit := do
  let files := args.toArray
  if files.isEmpty || files.size % 2 != 0 then
    throw (IO.userError "expected source and cases")
  for i in [0:files.size:2] do
    checkCases files[i]! files[i+1]!
