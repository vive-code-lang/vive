-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Syntax
import ViveProofs.Inference.Bodies.Entry
import ViveProofs.Inference.Returns

/-! Argument evaluation adds exactly the expected-type equation
    and the operand demands of the lexical expression. -/
namespace ViveProofs.Inference.Bodies
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Typed.admits (h : Typed path w e t ds) (req : Option Ty) : admits e req w.locals := by
  cases req <;> cases h <;> simp [Bodies.admits, *]

abbrev against (q : Problem) (i : Var) (σ : Assignment) := (world q σ,σ i)
abbrev Required (e : Expr) (path : String) : Rule (World × Ty) Unit := fun g _ => Typed path g.1 e g.2

theorem stored_ok (ready : Ready q) : Defines (unchanged Unit) q ctx (Rule.value fun _ => ()) (stored e q) :=
  unit (z := {q with stored := q.stored.insert e.site.key}) (Change.quiet ready rfl rfl rfl) (fun _ h => h)

theorem store (check : InContext a (typing a) (basis allowed)) (start : Context allowed q)
    (slot : i < q.store.size) :
    Defines (unchanged Unit) q (against q i) (Required a q.path)
      ((expression a (some i) >>= fun _ => stored a) q) := by
  have h := Defines.bind (next := fun _ => stored a) (after := Rule.value fun _ => ())
    ((basis allowed).captureType start slot) (check q i start slot) (fun _ _ _ first => stored_ok first.state.ready)
  exact h.congr (by simp [Rule.then,Rule.value,contextual,Required,typing,against,Basis.withType,basis,and_assoc])

theorem argument_value (eq : typeOf i q = .ok req z) (ok : Fits q.env req) :
    Calls.argument a i mode (expression a (some i)) other q =
      (Calls.checkValue a req mode >>= fun _ => expression a (some i) >>= fun _ => stored a) z := by
  unfold Calls.argument
  change EStateM.bind (typeOf _) _ q = _
  rw [EStateM.bind,eq]
  cases req with
  | none => simp [discard_then]
  | some t =>
    obtain ⟨⟨name,rfl⟩,_⟩ := ok.1
    simp [discard_then]

private theorem checked (check : InContext a (typing a) (basis allowed)) (start : Context allowed q)
    (slot : i < q.store.size) (ok : Fits q.env req) :
    Defines (unchanged Unit) q (against q i) (Required a q.path)
      ((Calls.checkValue a req mode >>= fun _ => expression a (some i) >>= fun _ => stored a) q) := by
  let test := fun g : World × Ty => admits a req g.1.locals
  have entry : Defines (unchanged Unit) q (against q i) (Rule.test test) (Calls.checkValue a req mode q) :=
    (precheck start.ready ok).congr fun _ _ _ => Iff.rfl
  have cont (z cs) (h : Change q z cs) : Defines (unchanged Unit) z (against q i) (Required a q.path)
      ((expression a (some i) >>= fun _ => stored a) z) := by
    have good := store check (start.after h) (Nat.lt_of_lt_of_le slot h.size)
    change Defines _ _ ((basis allowed).withType z i) _ _ at good
    rw [(basis allowed).sameType h.same,h.same.path] at good
    exact good
  have all := Defines.guarded ((basis allowed).captureType start slot) entry cont
  exact all.congr (fun _ _ _ => and_iff_right_of_imp (fun h => h.admits req))

theorem argument (check : InContext a (typing a) (basis allowed)) (ctx : Context allowed q)
    (slot : i < q.store.size) (ordinary : Copyable q i) (mode : ParamMode) (other : Solve Var) :
    Defines (unchanged Unit) q (against q i) (Required a q.path)
      (Calls.argument a i mode (expression a (some i)) other q) := by
  obtain ⟨req,z,eq,step,preserve,_⟩ := typeOf_stable ctx.ready i
  have ok : Fits q.env req := same_type eq ▸ ordinary.fits ctx.ready
  rw [argument_value eq ok]
  have result := checked (mode := mode) check (ctx.after step) (Nat.lt_of_lt_of_le slot step.size)
    (show Fits z.env req from step.same.env.symm ▸ ok)
  change Defines _ _ ((basis allowed).withType z i) _ _ at result
  rw [(basis allowed).sameType step.same,step.same.path] at result
  exact result.enter step preserve

def ignored (α : Type) : Reading α Unit := ⟨fun _ _ => (),fun _ _ => True,fun _ _ _ _ => rfl⟩

theorem reserve_arguments (ready : Ready q) :
    Defines (ignored Calls.Roots) q ctx (Rule.value fun _ => ()) ((typeOf p >>= Calls.reserve call a roots) q) := by
  obtain ⟨req,z,eq,step,preserve,known⟩ := typeOf_stable ready p
  have quiet := defines_value (ctx := ctx) (decoder := ignored Calls.Roots) (x := roots) (select := fun _ => ())
    step preserve trivial (fun _ => rfl)
  change Defines _ _ _ _ (EStateM.bind (typeOf p) _ q)
  rw [EStateM.bind,eq]
  cases req with
  | none => exact quiet
  | some t =>
    obtain ⟨⟨n,rfl⟩,_⟩ := known _ rfl
    exact quiet

def actual (t : Token) (roots : Calls.Roots) (a : Expr) (f : Formal) : Solve Calls.Roots := do
  let p := f.2.1
  Calls.argument a p f.2.2 (expression a (some p)) (place a)
  Calls.reserve t a roots (← typeOf p)

theorem actual_defines (check : InContext a (typing a) (basis allowed)) (ctx : Context allowed q)
    (slot : f.2.1 < q.store.size) (ordinary : Copyable q f.2.1) :
    Defines (ignored Calls.Roots) q (against q f.2.1) (Required a q.path) (actual t roots a f q) := by
  let tail := typeOf f.2.1 >>= Calls.reserve t a roots
  have h := Defines.bind (next := fun _ => tail) (after := Rule.value fun _ => ())
    ((basis allowed).captureType ctx slot) (argument check ctx slot ordinary f.2.2 (place a))
    (fun _ _ _ first => reserve_arguments first.state.ready)
  exact h.congr (by simp [Rule.then,Rule.value,Required,Basis.withType,basis,against])

end ViveProofs.Inference.Bodies
