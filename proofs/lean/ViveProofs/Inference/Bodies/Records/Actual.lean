-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Context

/-! An ordinary procedure argument contributes the
    expected-type equation and the obligations of its
    record expression. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Typed.admits (h : Typed env path w e t ds) (req : Option Ty) : admits e req w.locals := by
  cases req <;> cases h <;> simp [Bodies.admits, *]

abbrev Required (env : TypeEnv) (e : Expr) (path : String) : Rule (World × Ty) Unit := fun g _ => Typed env path g.1 e g.2

theorem store (check : InContext a (typing env a) (basis env allowed)) (start : Context env allowed q)
    (slot : i < q.store.size) :
    Defines (unchanged Unit) q (against q i) (Required env a q.path)
      ((expression a (some i) >>= fun _ => stored a) q) := by
  have h := Defines.bind (next := fun _ => stored a) (after := Rule.value fun _ => ())
    ((basis env allowed).captureType start slot) (check q i start slot) (fun _ _ _ first => stored_ok first.state.ready)
  exact h.congr (by simp [Rule.then,Rule.value,contextual,Required,typing,against,Basis.withType,basis,and_assoc])

private theorem checked (check : InContext a (typing env a) (basis env allowed)) (start : Context env allowed q)
    (slot : i < q.store.size) (ok : Fits q.env req) :
    Defines (unchanged Unit) q (against q i) (Required env a q.path)
      ((Calls.checkValue a req mode >>= fun _ => expression a (some i) >>= fun _ => stored a) q) := by
  let test := fun g : World × Ty => admits a req g.1.locals
  have entry : Defines (unchanged Unit) q (against q i) (Rule.test test) (Calls.checkValue a req mode q) :=
    (precheck start.ready ok).congr fun _ _ _ => Iff.rfl
  have cont (z cs) (h : Change q z cs) : Defines (unchanged Unit) z (against q i) (Required env a q.path)
      ((expression a (some i) >>= fun _ => stored a) z) := by
    have good := store check (start.after h) (Nat.lt_of_lt_of_le slot h.size)
    change Defines _ _ ((basis env allowed).withType z i) _ _ at good
    rw [(basis env allowed).sameType h.same,h.same.path] at good
    exact good
  have all := Defines.guarded ((basis env allowed).captureType start slot) entry cont
  exact all.congr (fun _ _ _ => and_iff_right_of_imp (fun h => h.admits req))

theorem argument (check : InContext a (typing env a) (basis env allowed)) (ctx : Context env allowed q)
    (slot : i < q.store.size) (ordinary : Copyable q i) (mode : ParamMode) (other : Solve Var) :
    Defines (unchanged Unit) q (against q i) (Required env a q.path)
      (Calls.argument a i mode (expression a (some i)) other q) := by
  obtain ⟨req,z,eq,step,preserve,_⟩ := typeOf_stable ctx.ready i
  have ok : Fits q.env req := same_type eq ▸ ordinary.fits ctx.ready
  rw [argument_value eq ok]
  have result := checked (mode := mode) check (ctx.after step) (Nat.lt_of_lt_of_le slot step.size)
    (show Fits z.env req from step.same.env.symm ▸ ok)
  change Defines _ _ ((basis env allowed).withType z i) _ _ at result
  rw [(basis env allowed).sameType step.same,step.same.path] at result
  exact result.enter step preserve

theorem actual_defines (check : InContext a (typing env a) (basis env allowed)) (ctx : Context env allowed q)
    (slot : f.2.1 < q.store.size) (ordinary : Copyable q f.2.1) :
    Defines (ignored Calls.Roots) q (against q f.2.1) (Required env a q.path) (actual t roots a f q) := by
  let tail := typeOf f.2.1 >>= Calls.reserve t a roots
  have h := Defines.bind (next := fun _ => tail) (after := Rule.value fun _ => ())
    ((basis env allowed).captureType ctx slot) (argument check ctx slot ordinary f.2.2 (place a))
    (fun _ _ _ first => reserve_arguments first.state.ready)
  exact h.congr (by simp [Rule.then,Rule.value,Required,Basis.withType,basis,against])

end ViveProofs.Inference.Bodies.Records
