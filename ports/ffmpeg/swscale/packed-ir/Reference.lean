import Vive.Values.Run

open Vive.Values

private def byteList (text : String) : IO ByteArray := do
  if text == "-" then return ⟨#[]⟩
  let values ← (text.splitOn ",").mapM fun token => do
    let some n := token.toNat? | throw <| IO.userError s!"bad byte '{token}'"
    return n.toUInt8
  return ⟨values.toArray⟩

def main (args : List String) : IO Unit := do
  let [source, cases] := args | throw <| IO.userError "expected map source and cases"
  let p ← IO.ofExcept <| check (← readProgram source)
  for line in (← IO.FS.readFile cases).splitOn "\n" do
    if line.isEmpty then continue
    let name :: input :: output :: status :: captured := line.splitOn " " | throw <| IO.userError line
    let some proc := p.procs.find? (·.decl.name == name) | throw <| IO.userError name
    let inPlace := proc.decl.args.head?.any (fun a => a.ty == .mutbytes)
    let src ← byteList input
    let want ← byteList output
    let initial : ByteArray := ⟨Array.replicate want.size (231 : UInt8)⟩
    let viewsIn : List HostInput := if inPlace then [.mutbytes src] else [.bytes src, .mutbytes initial]
    let arguments ← captured.mapM fun token => do
      let some n := token.toNat? | throw <| IO.userError token
      return HostInput.word n.toUInt64
    let (report, views) ← IO.ofExcept <| runHostObserved p name (viewsIn ++ arguments)
    let word := if status == "err" || status == "fault" then none else status.toNat?.map Nat.toUInt64
    unless report.ok == word.isSome && report.word == word && report.fault.isSome == (status == "fault") &&
        views.map ByteArray.data == (if inPlace then #[want.data] else #[src.data, want.data]) do
      throw <| IO.userError s!"reference disagreement: {line}"
