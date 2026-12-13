import Vive.Compiler.Load
import Vive.Compiler.Entries
import Vive.Core.Run
import Vive.Core.WordDemand
import Vive.Core.WordNarrow.Plan

open Vive.Core

private def word (s : String) : IO UInt64 := do
  let some n := s.toNat? | throw (IO.userError s)
  return n.toUInt64

private def readBytes (text : String) : IO ByteArray := do
  if text == "-" then return ⟨#[]⟩
  return ⟨← (text.splitOn ",").toArray.mapM fun s => do return (← word s).toUInt8⟩

def main (args : List String) : IO Unit := do
  let [source,cases] := args | throw (IO.userError "expected a program and cases")
  let files ← Vive.Source.load source
  let p ← IO.ofExcept (Vive.Compiler.fromFiles files)
  let root := files.texts.head!.1
  let members := Vive.Compiler.Entries.published files root
  let resolve := fun name => IO.ofExcept (Vive.Compiler.Entries.inFile p root name members)
  let q ← IO.ofExcept (p.procedure (← resolve "peak_quotient"))
  let some plan := WordDemand.analyze q (StoredWord.analyze q) | throw (IO.userError "missing width plan")
  unless plan.locals.any (fun i => q.decl.slots[i]!.name == "peak") do
    throw (IO.userError "the cell maximum needs only 32 bits")
  let tags ← IO.ofExcept (p.procedure (← resolve "tag_bits"))
  let narrow := (WordNarrow.select p tags).toList.map fun i => tags.decl.slots[i]!.name
  unless narrow.contains "tag" && !narrow.contains "full" do
    throw (IO.userError "tag_pair returns one narrow and one full word")
  let mut count := 0
  for row in (← IO.FS.readFile cases).splitOn "\n" do
    if row.isEmpty then continue
    let [name,bytes,seed,mode,result] := row.splitOn " " | throw (IO.userError row)
    let data ← readBytes bytes
    let expected ← if result == "-" then pure [] else do pure [← word result]
    let inputs := [HostInput.bytes data,.word (← word seed),.word (← word mode)]
    let (r,m) ← IO.ofExcept (runHostObserved p (← resolve name) inputs)
    unless r.fault.isNone && r.ok == !expected.isEmpty && r.outputs.map Prod.snd == expected &&
        m.map ByteArray.data == #[data.data] do throw (IO.userError row)
    count := count + 1
  IO.println s!"Core matched {count} word cases and input views"
