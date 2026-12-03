-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Facts
import Vive.C.Scalar.Peeling.Writes

/-! Determine which lexical locals must be initialized on entry to
    each label. An unconditional assignment supplies a new word.
    The backward computation proposes facts for the edge validator. -/
namespace Vive.C.Scalar.Motion

def assigned : Block → Option Place
  | .transfer ⟨_,[.assign (.outer p) _],_⟩ => some p
  | _ => none

abbrev Produced (w : Worker) (b : Block) (x : Place) :=
  assigned b = some x ∧ (w.vars[w.address x]?).map Variable.ty = some .u64

abbrev Requests (α : Type) := Std.HashMap String (List α)

def requirements [BEq α] (w : Worker) (establish : Block → Option α) (seeds : List (String × List α)) :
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
      let written := establish b
      for next in Peeling.edges b do
        for x in needed.getD next [] do
          if written != some x && !args.contains x then args := x :: args
      if before.length != args.length then
        changed := true
        needed := needed.insert pc args
    if !changed then break
  return needed

end Vive.C.Scalar.Motion
