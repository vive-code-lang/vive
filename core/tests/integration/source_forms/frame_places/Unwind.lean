import Vive.Compiler.Load
import Vive.Core.Run

open Vive.Core

private def ordered := "proc trapped in a:owner else:owner ok - err -\n  unwind { a `else` }\nHere: fault\nend"

#guard (Vive.Compiler.fromSource ordered).isOk
#guard !(Vive.Compiler.fromSource (ordered.replace "Here:" "  locals n:word\n ")).isOk

private def sharedOrder : Result Bool := do
  let g ← Vive.Compiler.fromSource "record Pair left right:owner
proc worker in v:bytes ok v err v
  return ok
end
pub proc cut in v:bytes n:word ok v n err v n !{spawn}
  locals a b:owner pair:Pair
  owner.from a n ?
  owner.from b n else cleanup
  pack pair a b
  eq n 0 -> early run
  unwind pair.left pair
early: fault
run: parallel worker v | worker v -> late late late late late
  unwind pair.left pair
late: fault
cleanup: drop a
  return err
end"
  for n in [0,1] do
    let (r,_) ← runHostObserved g "cut" [.bytes ⟨#[42]⟩,.word n]
    unless r.fault.isSome && r.ownersReleased.toList == [0,1] do return false
  return true

#guard sharedOrder.toOption == some true

def main (sources : List String) : IO Unit := do
  for file in sources do
    let graph ← Vive.Compiler.load file
    for direct in [0, 1, 2, 3, 4, 5] do
      for mode in [0, 1] do
        for raw in [0, 1, 8] do
          let (r, _) ← IO.ofExcept (runHostObserved graph "run" [.word raw, .word mode, .word direct])
          let retained := if mode == 0 then [1, 0] else [0, 1]
          let order :=
            -- Packet declares tail last, so it releases before both fields of pair.
            if direct == 5 && raw == 0 then [0, 2, 1]
            else if direct >= 4 then [2, 1, 0]
            else if direct == 3 then [0, 1]
            -- A captured edit follows the written inputs of the local function.
            else if direct == 2 then if mode == 1 then [2, 0, 1] else [1, 0, 2]
            else if direct == 1 && raw == 0 then retained ++ [2] else 2 :: retained
          let value := if raw == 0 || direct == 2 || direct == 3 then none else some (if raw == 1 then 1 else 9)
          unless r.ok == value.isSome && r.fault.isSome == value.isNone && r.word == value &&
              r.ownersReleased.toList == order && r.elementsHeld == 0 do
            throw (IO.userError s!"{file} run({raw}, {mode}, {direct}) expected {order}, observed {repr r}")
          let trace := String.intercalate " " (r.ownersReleased.toList.map toString)
          IO.println s!"{trace} {r.ok.toNat} {r.word.getD 73}"
