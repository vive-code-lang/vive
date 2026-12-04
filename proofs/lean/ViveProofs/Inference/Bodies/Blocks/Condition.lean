-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Blocks.Syntax

/-! A condition checks its expression against Bool. Success
    contributes the requirements of that expression in
    order and leaves the lexical environment available. -/
namespace ViveProofs.Inference.Bodies.Blocks
open Vive.Surface Vive.Surface.Elaboration Unification

def thenFixed (r : Rule World α) (s : α → Rule World β) : Rule World β :=
  r.then fun g => s g.2 g.1

theorem fixed_then (r : Rule World α) (s : α → Rule World β) :
    sequence (fixed r) (fun x => fixed (s x)) = fixed (thenFixed r s) := by
  funext w ⟨v,z⟩ ds
  apply propext
  constructor
  · rintro ⟨⟨x,y⟩,xs,ys,⟨p,rfl⟩,⟨q,eq⟩,d⟩
    exact ⟨⟨x,xs,ys,p,q,d⟩,eq⟩
  · rintro ⟨⟨x,xs,ys,p,q,d⟩,eq⟩
    exact ⟨(x,w),xs,ys,⟨p,rfl⟩,⟨q,eq⟩,d⟩

theorem Tracks.follow {act : Solve α} {next : α → Solve β} (ctx : Context allowed q)
    (h : Tracks q (world q) (fixed r) act)
    (k : ∀ x z cs, Delta q z cs → Tracks z (world z) (fixed (rules x)) (next x)) :
    Tracks q (world q) (fixed (thenFixed r rules)) (act >>= next) := by
  rw [←fixed_then]
  exact Tracks.sequence ctx.captures h k

theorem pure_fixed (ctx : Context allowed q) (v : α) :
    Tracks q (world q) (fixed (Rule.value (fun _ => v))) (pure v) :=
  (Tracks.pure ctx v).congr (by
    intro σ ⟨a,w⟩ ds
    simp [Rule.value,fixed,and_assoc,and_comm,and_left_comm])

def dropping (spec : Rule World α) (v : β) : Rule World β :=
  fun w t ds => (∃ x, spec w x ds) ∧ t = v

theorem Tracks.dropping {act : Solve α} (ctx : Context allowed q) (h : Tracks q (world q) (fixed rule) act) (v : β) :
    Tracks q (world q) (fixed (Blocks.dropping rule v)) (act >>= fun _ => Pure.pure v) := by
  have all := Tracks.follow (rules := fun _ => Rule.value fun _ => v) (next := fun _ => Pure.pure v)
    ctx h (fun _ _ _ next => pure_fixed (ctx.after next) v)
  exact all.congr (by simp [thenFixed,Rule.then,Rule.value,fixed,Blocks.dropping,exists_and_right,and_assoc])

def test (path : String) (e : Expr) : Rule World Unit := fun w _ => Typed path w e boolTy
def condition (e : Expr) := expectType e boolTy >>= fun _ => pure ()

theorem conditional (form : Term allowed e) (ctx : Context allowed q) :
    Tracks q (world q) (fixed (test q.path e)) (condition e) := by
  have r := form.read.expected.ascribed ctx ctx.ready.boolean
  let result : Rule (World × Ty) Unit := Rule.value fun _ => ()
  have checked := Defines.bind (next := fun _ => (pure () : Solve Unit)) (after := result)
    (right := unchanged Unit) ctx.captures r (by
      intro _ z _ next
      exact defines_value (Change.quiet next.state.ready rfl rfl rfl) (fun _ h => h) trivial (fun _ => rfl))
  exact fixed_world ctx (checked.congr (by simp [Rule.then,Rule.value,result,ascribed,typing,test]))

end ViveProofs.Inference.Bodies.Blocks
