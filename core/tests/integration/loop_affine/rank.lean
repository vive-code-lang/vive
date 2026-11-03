import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def bytes (s : String) : ByteArray :=
  if s == "-" then {} else ⟨(s.splitOn ",").toArray.map fun n => n.toNat!.toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,records] := args | throw (IO.userError "expected source and cases")
  let program ← Vive.Compiler.load source
  let mut entries : Std.HashMap String HostEntry := {}
  let mut count := 0
  for line in (← IO.FS.readFile records).splitOn "\n" do
    if line.isEmpty then continue
    let [name,src,dst,words,status,output] := line.splitOn " " | throw (IO.userError line)
    let entry ← match entries[name]? with
      | some entry => pure entry
      | none => IO.ofExcept (prepareHostEntry program name)
    entries := entries.insert name entry
    let reads := if src == "_" then #[] else #[bytes src]
    let inputs := (reads.toList.map HostInput.bytes) ++ [.mutbytes (bytes dst)] ++
      ((words.splitOn ",").map fun n => .word n.toNat!.toUInt64)
    let (report,regions) ← IO.ofExcept (entry.runObserved inputs 200000)
    unless report.fault.isNone && report.ok == (status == "1") &&
        regions.map ByteArray.data == (reads.push (bytes output)).map ByteArray.data &&
        report.ownersCreated == report.ownersReleased.size && report.elementsHeld == 0 do
      throw (IO.userError s!"rank fixture {count}: {name} {words} {repr report}")
    count := count + 1
  IO.println s!"Reference matched {count} rank, dependence and IDCT outcomes."
