-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Rules

/-! The actual argument of an ordinary procedure checks
    against its shared parameter and contributes the
    suggestions of every conversion in the argument. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def required (dest : Targets) (e : Expr) (path : String) : Policy (World × Ty) Unit :=
  fun g out => Value dest path g.1 e g.2 out.2

private theorem stored_ (r : Reads heads a) (ctx : Input heads q) (n : i < q.store.size) :
    Describes (unchanged Unit) q (against q i) (required heads.target a q.path)
      ((expression a (some i) >>= fun _ => stored a) q) := by
  have h := Describes.follow (next := fun _ => stored a) (after := Rule.value fun _ => ())
    (ctx.capturesType n) (r.checked q i ctx n) (fun _ _ _ _ read => stored_ok read.move.ready)
  exact h.congr (by simp [follow,Rule.value,expected,required,spec,and_assoc])

private theorem checked (r : Reads heads a) (ctx : Input heads q)
    (n : i < q.store.size) (ok : Fits q.env req) :
    Describes (unchanged Unit) q (against q i) (required heads.target a q.path)
      ((Calls.checkValue a req mode >>= fun _ => expression a (some i) >>= fun _ => stored a) q) := by
  let test := fun g : World × Ty => admits a req g.1.locals
  have entry : Defines (unchanged Unit) q (against q i) (Rule.test test) (Calls.checkValue a req mode q) :=
    (precheck ctx.ready ok).congr fun _ _ _ => Iff.rfl
  let after : Policy ((World × Ty) × Unit) Unit := fun g => required heads.target a q.path g.1
  have all := begin_ (next := fun _ => expression a (some i) >>= fun _ => stored a)
    (after := after) (right := unchanged Unit) (ctx.capturesType n) entry (by
      intro _ z _ h
      have good := stored_ r (ctx.after (erased h.state)) (Nat.lt_of_lt_of_le n h.state.size)
      rw [(erased h.state).against,h.state.same.path] at good
      exact good.congr fun _ _ _ => Iff.rfl)
  apply all.congr
  intro σ val ds
  simp [proceed,Rule.test,after,test,required,and_assoc]
  exact fun h => h.admits req

theorem argument (r : Reads heads a) (ctx : Input heads q)
    (n : i < q.store.size) (ordinary : Copyable q i) (mode : ParamMode) (other : Solve Var) :
    Describes (unchanged Unit) q (against q i) (required heads.target a q.path)
      (Calls.argument a i mode (expression a (some i)) other q) := by
  obtain ⟨req,z,eq,step,preserve,_⟩ := typeOf_stable ctx.ready i
  have ok : Fits q.env req := same_type eq ▸ ordinary.fits ctx.ready
  rw [argument_value eq ok]
  have result := checked (mode := mode) r (ctx.after (erased step)) (Nat.lt_of_lt_of_le n step.size)
    (show Fits z.env req from step.same.env.symm ▸ ok)
  rw [(erased step).against,step.same.path] at result
  exact result.enter step preserve

theorem actual_correct (r : Reads heads a) (ctx : Input heads q)
    (slot : f.2.1 < q.store.size) (ordinary : Copyable q f.2.1) :
    Describes (ignored Calls.Roots) q (against q f.2.1) (required heads.target a q.path) (actual t roots a f q) := by
  let tail := typeOf f.2.1 >>= Calls.reserve t a roots
  have h := Describes.follow (next := fun _ => tail) (after := Rule.value fun _ => ())
    (ctx.capturesType slot) (argument r ctx slot ordinary f.2.2 (place a))
    (fun _ _ _ _ first => reserve_arguments first.move.ready)
  exact h.congr (by simp [follow,Rule.value,required])

end ViveProofs.Inference.Bodies.Conversions
