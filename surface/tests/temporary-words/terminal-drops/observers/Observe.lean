import Vive.Values.Syntax
import Vive.Values.Run

open Vive.Values Vive.Values.Reference

private def word (v : Option Value) : String :=
  match v with | none => "_" | some (.word n) => toString n | _ => "other"

private def runCase (p : Checked) (entry : String) (flag : UInt64) : IO Unit := do
  let actuals : Slots := #[some (.word flag), none]
  let raw ← IO.ofExcept (runOpaqueObserved p entry actuals)
  let (r, memory) ← IO.ofExcept (runHostObserved p entry [.word flag])
  let spend := (List.range 16).find? (fun fuel => (runHostObserved p entry [.word flag] fuel).isOk)
  IO.println s!"{entry} flag={flag} ok={r.ok} outputs={r.outputs} alloc={r.allocationsAttempted} held={r.elementsHeld} release={r.ownersReleased} byteRegions={memory.size} opaque={raw.slots.toList.map word} opaqueRelease={raw.dropped} fuel={spend}"

def main (args : List String) : IO Unit := do
  let [a,b] := args | throw <| IO.userError "expected both Core programs"
  for src in [a,b] do
    IO.println src
    let p ← IO.ofExcept <| check (← readProgram src)
    for entry in ["leaf","caller"] do
      for flag in ([0,1] : List UInt64) do runCase p entry flag
