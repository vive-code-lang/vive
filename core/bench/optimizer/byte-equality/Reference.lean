import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def bytes (s : String) : ByteArray :=
  if s == "-" then {} else ⟨(s.splitOn ",").toArray.map (fun n => n.toNat!.toUInt8)⟩

def main (args : List String) : IO Unit := do
  let [source, data] := args | throw (IO.userError "expected program and cases")
  let p ← Vive.Compiler.load source
  let mut n := 0
  for row in (← IO.FS.readFile data).splitOn "\n" do
    if row.isEmpty then continue
    let [name,l,r,start,limit,expected] := row.splitOn " " | throw (IO.userError row)
    let a := bytes l
    let b := bytes r
    let controls : List HostInput := if name == "text_equal" then [] else
      [.word start.toNat!.toUInt64,.word limit.toNat!.toUInt64]
    let (result,views) ← IO.ofExcept (runHostObserved p name ([.bytes a,.bytes b] ++ controls))
    let outputs := if expected == "err" then [] else [expected.toNat!.toUInt64]
    unless result.ok == (expected != "err") && result.fault.isNone && result.allocationsAttempted == 0 &&
        result.outputs.map Prod.snd == outputs &&
        views.map ByteArray.data == #[a.data,b.data] do throw (IO.userError row)
    n := n+1
  IO.println s!"{n} reference frames"
