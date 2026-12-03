-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Heads

/-! Discovery instantiates one numeric plan per call. Each open position
    shares the binder, including a binder-valued result. A closed
    position constrains only its own actual or the received result. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

def slotType (v : Var) (slot : Option Ty) (σ : Assignment) := slot.getD (σ v)

theorem slot_reads {q : Snapshot old} (ok : bounded q) (binder : i < width q) (p : Option Ty) :
    Reads q (templateSlot i p q) (fun σ t => t = slotType i p σ) := by
  cases p with
  | none => exact (Reads.pure ok i binder).congr (by simp [slotType, eq_comm])
  | some t => exact (allocate_reads ok (some t)).congr (by simp [slotType, FromAnchor])

theorem plan_template (binder : i < n) (p : Option Ty) : Plan lang keys n (@templateArg old i) (slotType i) p := by
  refine ⟨fun σ τ same => by unfold slotType; rw [same i binder], ?_⟩
  intro a gen q ins large
  have pos := slot_reads ins.bounded (Nat.lt_of_lt_of_le binder large) p
  obtain ⟨arg, kept⟩ := gen.expected (ins.after pos.grows pos.locals) pos.allocated true
  have same : wanted lang (templateSlot i p q).2 a = wanted lang q a := by
    unfold wanted
    rw [named_eq pos.locals]
  rw [same] at arg
  have both := Transfer.then (after := fun σ ty (_ : Unit) => wanted lang q a σ ty) pos.toTransfer arg (by
    intro σ τ agree
    dsimp only
    rw [ins.wanted _ _ _ agree])
  exact ⟨both.congr (by simp), kept.trans pos.locals⟩

def InstanceRule (lang : Language) (q : Data) (args : Array Expr) (plan : NumericTemplate)
    (expected : Option Var) (σ : Assignment) (binder result : Ty) :=
  uses (Contract lang σ) (named q σ) args plan binder ∧ result = plan.resultType.getD binder ∧ Matches expected σ result

theorem Inputs.instanceRule (ins : Inputs lang keys q) (slot : Allocated (width q) expected)
    (args : Array Expr) (plan : NumericTemplate) :
    Captures (width q) (InstanceRule lang q args plan expected) := by
  intro σ τ same
  unfold InstanceRule
  rw [ins.headers.contracts _ _ same, ins.locals.stable _ _ same, slot.stable _ _ same]

private theorem attach_var (i : Var) (expected : Option Var) (q : Snapshot old) : (attach i expected q).1 = i := by
  cases expected <;> rfl

private theorem instance_result (i : Var) (plan : NumericTemplate) (args : Array Expr) (expected : Option Var)
    (q : Snapshot old) :
    let pos := templateSlot i plan.resultType q
    let out := attach pos.1 expected pos.2
    instanceBody i plan args expected q = (out.1, (templateArgs i args plan out.2).2) := by
  dsimp only
  rw [attach_var]
  rfl

theorem instance_reads {q : Snapshot old} (ins : Inputs lang keys q) (children : ∀ a ∈ args, Generates lang keys a)
    (slot : Allocated (width q) expected) (binder : i < width q) (plan : NumericTemplate) :
    Reads q (instanceBody i plan args expected q) (fun σ => InstanceRule lang q args plan expected σ (σ i)) := by
  rw [instance_result, templateArgs_sequence]
  have mark := (slot_reads ins.bounded binder plan.resultType).attach slot
  have position (p) := plan_template (lang := lang) (keys := keys) (old := old) binder p
  obtain ⟨actuals, same⟩ := sequence_establishes (xs := args.toList) (ys := plan.parameterTypes.toList)
    (ins.after mark.grows mark.locals) (by simpa using children) (fun p _ => (position p).grow mark.grows.size)
  rw [Arguments.same mark.locals] at actuals
  have both := mark.follow actuals same (Arguments.stable ins (fun p _ => (position p).stable))
  exact both.congr (by
    intro σ ty
    exact ⟨fun ⟨res, fields⟩ => ⟨fields, res⟩, fun ⟨fields, res⟩ => ⟨res, fields⟩⟩)

/-- Each occurrence has its own existential binder. Its repeated
    positions refer to one nominal type within that occurrence. -/
theorem handles_template (head : Calls.Named lang.calls name (.template plan))
    (arity : args.size = plan.parameterTypes.size) (children : ∀ a ∈ args, Generates lang keys a) :
    Handles lang keys (.template plan) (.call name args) args := by
  intro old q ins expected slot
  have mark := allocate_reads ins.bounded none
  have inst := instance_reads (ins.after mark.grows mark.locals) children (slot.grow mark.grows.size) mark.allocated plan
  have same : InstanceRule lang (allocate none q).2 args plan expected = InstanceRule lang q args plan expected := rfl
  rw [same] at inst
  have out := mark.then inst (ins.instanceRule slot args plan)
  exact out.congr (by
    intro σ ty
    simp only [wanted, value_template head arity, InstanceRule]
    constructor
    · rintro ⟨binder, _, fields, res, context⟩
      exact ⟨⟨binder, fields, res⟩, context⟩
    · rintro ⟨⟨binder, fields, res⟩, context⟩
      exact ⟨binder, by simp [FromAnchor], fields, res, context⟩)

end ViveProofs.Inference.Discovery
