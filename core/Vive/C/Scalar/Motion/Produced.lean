-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Facts
import Vive.C.Scalar.Peeling.Writes
import Std.Data.HashMap.Basic

/-! Determine which lexical locals must be initialized on entry to
    each label. An unconditional assignment supplies a new word.
    The backward computation proposes facts for the edge validator. -/
namespace Vive.C.Scalar.Motion

/-- Every path to this exit contains a write to the selected
    object. A different direct exit skips the remaining actions. -/
def writesBefore (addr : Address) (i : Nat) (label : String) : List Action → Bool
  | [] => false
  | op :: rest => Peeling.writes addr op == some i ||
    (Peeling.destination op != some label && writesBefore addr i label rest)

def produces (w : Worker) (b : Block) (label : String) (p : Place) :=
  match b with
  | .transfer f =>
    let i := w.address p
    writesBefore w.address i label f.body && ((w.vars[i]?).map Variable.ty == some CType.u64)
  | _ => false

abbrev Requests (α : Type) := Std.HashMap String (List α)

def requirements [BEq α] (w : Worker) (establish : Block → String → α → Bool) (seeds : List (String × List α)) :
    Requests α := Id.run do
  let mut needed : Requests α := {}
  if seeds.isEmpty then return needed
  for (pc,args) in seeds do needed := needed.insert pc args
  let sequence := w.blocks.reverse
  for _ in sequence do
    let mut changed := false
    for (pc,b) in sequence do
      let before := needed.getD pc []
      let mut args := before
      for next in Peeling.edges b do
        for x in needed.getD next [] do
          if !args.contains x && !establish b next x then args := x :: args
      if before.length != args.length then
        changed := true
        needed := needed.insert pc args
    if !changed then break
  return needed

end Vive.C.Scalar.Motion
