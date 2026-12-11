-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall.Command
import Vive.Compiler.Load

open Vive.Core

private def bytes (s : String) : ByteArray :=
  if s == "-" then {} else ⟨(s.splitOn ",").toArray.map fun n => n.toNat!.toUInt8⟩

private def regionDifference (actual expected : Array ByteArray) : String := Id.run do
  for i in [:min actual.size expected.size] do
    let got := actual[i]!
    let want := expected[i]!
    if got.size != want.size then
      return s!"view {i} expected {want.size} bytes, got {got.size}"
    for j in [:got.size] do
      if got[j]! != want[j]! then
        return s!"view {i} byte {j} expected {want[j]!}, got {got[j]!}"
  return s!"expected {expected.size} views, got {actual.size}"

private def checkFrames (program : Checked) (records : String) : IO Unit := do
  let mut entries : Std.HashMap String HostEntry := {}
  let mut count := 0
  for line in (← IO.FS.readFile records).splitOn "\n" do
    if line.isEmpty then continue
    let [name,src,dst,words,status,output] := line.splitOn " " | throw (IO.userError line)
    let entry ← match entries[name]? with
      | some entry => pure entry
      | none => IO.ofExcept (prepareHostEntry program name)
    entries := entries.insert name entry
    let reads := if src == "_" then #[] else (src.splitOn "/").toArray.map bytes
    let inputs := (reads.toList.map HostInput.bytes) ++ [.mutbytes (bytes dst)] ++
      (if words == "_" then [] else (words.splitOn ",").map fun n => .word n.toNat!.toUInt64)
    let (report,regions) ← IO.ofExcept (entry.runObserved inputs 200000)
    let outcome := (if report.ok then "1" else "0") :: report.outputs.map (toString ·.2)
    let observed := String.intercalate "/" outcome
    unless report.fault.isNone && observed == status &&
        report.ownersCreated == report.ownersReleased.size && report.elementsHeld == 0 do
      throw (IO.userError s!"byte frame {count}: {name} {words} expected {status}, got {observed} {repr report}")
    let expected := reads.push (bytes output)
    unless regions.map ByteArray.data == expected.map ByteArray.data do
      throw (IO.userError s!"byte frame {count}: {name} {words} {regionDifference regions expected}")
    count := count + 1
  IO.println s!"Reference matched {count} expected outcomes and byte regions."

private def positionalCalls (program : Checked) : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let args ← IO.ofExcept ((Lean.Json.parse line).bind (Lean.fromJson? (α := List String)))
    IO.println (← IO.ofExcept (Vive.Compiler.HostCall.runEntry program args))

def main : List String → IO Unit
  | ["frames", source, records] => do checkFrames (← Vive.Compiler.load source) records
  | ["calls", source] => do positionalCalls (← Vive.Compiler.load source)
  | _ => throw (IO.userError "expected frames SOURCE CASES or calls SOURCE")
