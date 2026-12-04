-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Scripts.Compose
import ViveProofs.Inference.Bodies.Conversions.Scripts.Syntax

/-! A return supplies the enclosing result. A branch
    or loop condition supplies Bool. Each check retains
    exactly the internal conversion suggestions. -/
namespace ViveProofs.Inference.Bodies.Conversions.Scripts
open Vive.Surface Vive.Surface.Elaboration Unification

open Bodies.Blocks (Config config action observe output)


def test (dest : Targets) (p : String) (e : Expr) (t : Ty) (v : α) : Policy World α :=
  fun w out ds => out.1 = v ∧ Value dest p w e t out.2 ds

private theorem testing (reads_ : Reads lang e) (ctx : Input lang q) (ok : Ordinary q.env ty)
    (later : ∀ z cs, Moves q z cs → ∀ ctx' : Assignment → World × Ty,
      Defines (unchanged α) z ctx' (Rule.value fun _ => v) (next z)) :
    Describes (unchanged α) q (world q) (test lang.target q.path e ty v)
      ((expectType e ty >>= fun _ => next) q) := by
  have left := reads_.checked.ascribed ctx ok
  have both := Describes.follow (next := fun _ => next) ctx.captures left
    (fun _ z cs _ h => later z cs h.move _)
  exact both.congr (by
    intro σ ⟨t,k⟩ ds
    constructor
    · rintro ⟨_,_,_,⟨src,eq⟩,⟨val,rfl⟩,rfl⟩
      exact ⟨val,by simpa [spec,←eq] using src⟩
    · rintro ⟨val,src⟩
      exact ⟨_,ds,[],⟨src,rfl⟩,⟨val,rfl⟩,by simp⟩)

theorem conditional (r : Reads lang e) (ctx : Input lang q) :
    Tracks q (world q) (retains (test lang.target q.path e boolTy ())) (Blocks.condition e) := by
  apply retains_world ctx
  exact testing (next := pure ()) r ctx ctx.ready.boolean (fun _ _ h _ =>
    defines_value (Change.quiet h.ready rfl rfl rfl) (fun _ m => m) trivial (fun _ => rfl))

theorem returns (r : Reads lang e) (ctx : Entry lang q) :
    Tracks q (world q) (step lang.target (config q) (.ret site (some e))) (action (.ret site (some e)) lead) := by
  have run : Describes (unchanged Bool) q (world q) (test lang.target q.path e q.result true)
      (action (.ret site (some e)) lead q) := by
    obtain ⟨z,h,preserve,_,eq⟩ := Blocks.returned e site lead ctx.context.ready ctx.result
    rw [eq]
    have inner := ctx.after (erased h)
    have k := testing (next := returning e site) r inner.context inner.result (fun u _ step _ =>
      return_mark step.ready (show u.pending.isEmpty = true from (inner.after step).settled))
    rw [same_world h.same,h.same.path,h.same.result] at k
    rw [Blocks.give,h.same.result]
    exact k.enter h preserve
  exact (retains_world ctx.context run).congr (by
    intro σ ⟨⟨exit,w⟩,hs⟩ ds
    simp [retains,test,ret_iff,config,and_assoc,and_comm,and_left_comm])

end ViveProofs.Inference.Bodies.Conversions.Scripts
