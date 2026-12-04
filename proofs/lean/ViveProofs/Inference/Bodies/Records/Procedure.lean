-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Arguments

/-! Declared procedures use the positional list of
    argument types from the current ground table. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

theorem invokes {t : Token} {f : Signature} (ctx : Context env allowed q) (no : constructor? env t.text = none) (found : q.signatures[t.text]? = some f)
    (plain : ∀ slot ∈ f.params, Copyable q slot.2.1)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call t args) q.path) (invoke t args f q) := by
  by_cases eq : args.size = f.params.size
  · rw [sized eq]
    obtain ⟨bound,params⟩ := ctx.basic.allocated _ _ found
    have safe : Inputs q f.params.toList :=
      fun slot h => ⟨params _ (Array.mem_toList.mp h),plain _ (Array.mem_toList.mp h)⟩
    let first : Rule (World × Contract) Unit := fun g _ ds => Args env q.path g.1 args.toList g.2.inputs ds
    have old : Defines (ignored Calls.Roots) q (contractAt q f) first (Traversal.foldPairsM (actual t) {} args f.params q) :=
      (arguments args f.params eq ctx safe recur).congr fun _ _ _ => Iff.rfl
    let pick := fun g : (World × Contract) × Unit => g.1.2.result
    have all := Defines.bind (next := fun _ => mark t f.result) (after := Rule.value pick) (captureContract ctx.basic found)
      old (fun _ _ _ h => mark_defines t h.state.ready (Nat.lt_of_lt_of_le bound h.state.size) (fun _ => rfl))
    refine all.congr ?_
    intro σ v ds
    unfold typing
    rw [procedure_iff (by rw [resolve,no]; exact lookup_contract found σ)]
    simp [Rule.then,first,Rule.value,pick,contractAt,and_assoc]
    exact and_comm
  obtain ⟨msg,z,err⟩ := mismatched (t := t) eq q
  rw [err]
  intro σ v ds _ typed
  have h := (procedure_iff (by rw [resolve,no]; exact lookup_contract found σ)).mp typed
  exact eq (by simpa [contract] using h.2.length)

theorem procedure_core (ctx : Context env allowed q) (available : Procedure env allowed t) (expected : Option Var)
    (recur : ∀ a ∈ args, InContext a (typing env a) (basis env allowed)) :
    Defines variableRead q (world q) (typing env (.call t args) q.path) (expressionCore (.call t args) expected q) := by
  obtain ⟨f,target,params⟩ := ctx.basic.calls t available
  obtain ⟨z,step,preserve,_,run⟩ := invocation (args := args) ctx.ready target expected
  have found : z.signatures[t.text]? = some f := by rw [step.same.signatures]; exact target.2.2
  have done := invokes (ctx.after step) available.2 found (fun x hit => (params x hit).after step) recur
  rw [same_world step.same,step.same.path] at done
  rw [run]
  exact done.enter step preserve

end ViveProofs.Inference.Bodies.Records
