-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Compose
import ViveProofs.Inference.Bodies.Conversions.Scripts.Syntax

/-! Two actions that restore their scopes contribute
    the concatenation of their individual traces. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


def join (first : Policy World α) (next : α → Policy World β) : Policy World β :=
  chain first fun g => next g.2 g.1

theorem retains_join (first : Policy World α) (next : α → Policy World β) :
    sequence (retains first) (fun x => retains (next x)) = retains (join first next) := by
  funext w ⟨⟨val,z⟩,hs⟩ ds
  apply propext
  constructor
  · rintro ⟨⟨x,y⟩,a,b,ps,qs,⟨src,rfl⟩,⟨rhs,eq⟩,hi,us⟩
    exact ⟨⟨x,a,b,ps,qs,src,rhs,hi,us⟩,eq⟩
  · rintro ⟨⟨x,a,b,ps,qs,src,rhs,hi,us⟩,eq⟩
    exact ⟨(x,w),a,b,ps,qs,⟨src,rfl⟩,⟨rhs,eq⟩,hi,us⟩

theorem Tracks.join {act : Solve α} {next : α → Solve β} (ctx : Input lang q)
    (h : Tracks q (world q) (retains rule) act)
    (k : ∀ x z cs, Flow q z cs → Tracks z (world z) (retains (rules x)) (next x)) :
    Tracks q (world q) (retains (Scripts.join rule rules)) (act >>= next) := by
  rw [←retains_join]
  exact Tracks.sequence ctx.captures h k

def dropping (rule : Policy World α) (v : β) : Policy World β :=
  fun w out ds => (∃ x, rule w (x,out.2) ds) ∧ out.1 = v

theorem Tracks.dropping {act : Solve α} (ctx : Input lang q) (h : Tracks q (world q) (retains rule) act) (v : β) :
    Tracks q (world q) (retains (Scripts.dropping rule v)) (act >>= fun _ => Pure.pure v) := by
  have all := Tracks.thenFixed (f := fun _ y => (v,y)) (next := fun _ => Pure.pure v)
    ctx.captures h (fun _ _ _ next => Blocks.Tracks.pure (ctx.after next).base v)
  apply all.congr
  intro σ ⟨⟨a,w⟩,hs⟩ ds
  simp [Scripts.thenFixed,retains,Scripts.dropping,and_assoc,exists_and_left,exists_and_right]

end ViveProofs.Inference.Bodies.Conversions.Scripts
