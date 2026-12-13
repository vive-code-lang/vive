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

private abbrev Entries := Std.HashMap String HostEntry

private def prepare (program : Checked) (entries : Entries) (name : String) : IO (HostEntry × Entries) := do
  if let some entry := entries[name]? then return (entry, entries)
  let entry ← IO.ofExcept (prepareHostEntry program name)
  return (entry, entries.insert name entry)

private def released (report : RunReport) : Bool :=
  report.ownersCreated == report.ownersReleased.size && report.elementsHeld == 0

private def checkFrames (program : Checked) (records : String) : IO Unit := do
  let mut entries : Entries := {}
  let mut count := 0
  for line in (← IO.FS.readFile records).splitOn "\n" do
    if line.isEmpty then continue
    let [name,src,dst,words,status,output] := line.splitOn " " | throw (IO.userError line)
    let (entry,next) ← prepare program entries name
    entries := next
    let reads := if src == "_" then #[] else (src.splitOn "/").toArray.map bytes
    -- A scalar reader can observe its last byte view without writing it.
    let slot := (entry.proc.decl.args.filter (·.live))[reads.size]!
    let view := if slot.ty.isExclusiveView then HostInput.mutbytes else HostInput.bytes
    let inputs := (reads.toList.map HostInput.bytes) ++ [view (bytes dst)] ++
      (if words == "_" then [] else (words.splitOn ",").map fun n => .word n.toNat!.toUInt64)
    let (report,regions) ← IO.ofExcept (entry.runObserved inputs 200000)
    let outcome := (if report.ok then "1" else "0") :: report.outputs.map (toString ·.2)
    let observed := String.intercalate "/" outcome
    unless report.fault.isNone && observed == status && released report do
      throw (IO.userError s!"byte frame {count}: {name} {words} expected {status}, got {observed} {repr report}")
    let expected := reads.push (bytes output)
    unless regions.map ByteArray.data == expected.map ByteArray.data do
      throw (IO.userError s!"byte frame {count}: {name} {words} {regionDifference regions expected}")
    count := count + 1
  IO.println s!"Reference matched {count} expected outcomes and byte regions."

private def positionalCalls (program : Checked) (counts : Bool) : IO Unit := do
  let mut entries : Entries := {}
  let mut row := 0
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    row := row + 1
    let parsed := (Lean.Json.parse line).bind (Lean.fromJson? (α := List String))
    let args ← IO.ofExcept (parsed.mapError fun message => s!"line {row}: {message}")
    let name :: inputs := args | throw (IO.userError s!"line {row}: expected a procedure and its inputs")
    try
      let (entry,next) ← prepare program entries name
      entries := next
      let run ← IO.ofExcept (Vive.Compiler.HostCall.parseRunArgs inputs)
      let call ← IO.ofExcept (Vive.Compiler.HostCall.prepare program name run.positionals)
      let (stop, mem) ← IO.ofExcept (call.invoke entry run.fuel run.policy)
      let report ← IO.ofExcept (entry.report stop mem)
      let views := call.arguments.filter (fun arg => arg.byteRegion.isSome)
      unless report.2.size == views.length do
        throw (IO.userError s!"expected {views.length} byte regions, got {report.2.size}")
      for view in views, got in report.2 do
        if let .bytes before false := view.value then
          unless before.data == got.data do
            throw (IO.userError s!"read-only {view.name} changed: {regionDifference #[got] #[before]}")
      let outcome ← IO.ofExcept (call.observe stop report.2)
      unless released report.1 do throw (IO.userError s!"incomplete release: {repr report.1}")
      let mut json := Lean.toJson outcome
      if counts then
        json := json.setObjVal! "allocationsAttempted" (Lean.toJson report.1.allocationsAttempted)
        json := json.setObjVal! "ownersCreated" (Lean.toJson report.1.ownersCreated)
      IO.println json.compress
    catch err =>
      throw (IO.userError s!"line {row}, {name}: {err}")

def main : List String → IO Unit
  | ["frames", source, records] => do checkFrames (← Vive.Compiler.load source) records
  | ["calls", source] => do positionalCalls (← Vive.Compiler.load source) false
  | ["counts", source] => do positionalCalls (← Vive.Compiler.load source) true
  | _ => throw (IO.userError "expected frames SOURCE CASES, calls SOURCE or counts SOURCE")
