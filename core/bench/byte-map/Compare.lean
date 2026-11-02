import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def byteList (text : String) : IO ByteArray := do
  if text == "-" then return ⟨#[]⟩
  let values ← (text.splitOn ",").mapM fun token => do
    let some n := token.toNat? | throw <| IO.userError s!"bad byte '{token}'"
    return n.toUInt8
  return ⟨values.toArray⟩

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw <| IO.userError "expected map source and cases"
  let p ← Vive.Compiler.load source
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let name :: input :: output :: status :: captured := line.splitOn " " | throw <| IO.userError line
    let some spec := (p.procs.find? (·.decl.name == name)).bind (·.decl.byteMap) | throw <| IO.userError name
    let src ← byteList input
    let want ← byteList output
    let initial : ByteArray := ⟨Array.replicate want.size (231 : UInt8)⟩
    let viewsIn : List HostInput := if spec.inPlace then [.mutbytes src] else [.bytes src, .mutbytes initial]
    let arguments ← captured.mapM fun token => do
      if spec.capture == some .bytes then return HostInput.bytes (← byteList token)
      let some n := token.toNat? | throw <| IO.userError token
      return HostInput.word n.toUInt64
    let (report, views) ← IO.ofExcept <| runHostObserved p name (viewsIn ++ arguments)
    let word := if status == "err" || status == "fault" then none else status.toNat?.map Nat.toUInt64
    let result := if spec.inPlace then #[want.data] else #[src.data, want.data]
    let borrowed := arguments.toArray.filterMap fun
      | .bytes data => some data.data
      | _ => none
    unless report.ok == word.isSome && report.word == word && report.fault.isSome == (status == "fault") &&
        views.map ByteArray.data == result ++ borrowed do
      throw <| IO.userError s!"reference disagreement: {line}"
