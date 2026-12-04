-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Arguments
import ViveProofs.Inference.Bodies.Conversions.Dispatch

/-! An ordinary callee and a domain conversion share
    the value-call syntax. Their source rules distinguish
    procedure parameters from numeric suggestions. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem invokes {t : Token} {f : Signature} (ctx : Input heads q) (ordinary : heads.target t = none) (found : q.signatures[t.text]? = some f)
    (plain : ∀ slot ∈ f.params, Copyable q slot.2.1)
    (recur : ∀ a ∈ args, Reads heads a) :
    Describes variableRead q (world q) (spec heads.target (.call t args) q.path) (invoke t args f q) := by
  by_cases eq : args.size = f.params.size
  · rw [sized eq]
    obtain ⟨bound,params⟩ := ctx.base.allocated _ _ found
    have safe : Inputs q f.params.toList :=
      fun slot h => ⟨params _ (Array.mem_toList.mp h),plain _ (Array.mem_toList.mp h)⟩
    let first : Policy (World × Contract) Unit := fun g out ds => Arguments heads.target q.path g.1 args.toList g.2.inputs out.2 ds
    have old : Describes (ignored Calls.Roots) q (contractAt q f) first (Traversal.foldPairsM (actual t) {} args f.params q) :=
      (arguments args f.params eq ctx safe recur).congr fun _ _ _ => Iff.rfl
    let pick := fun g : (World × Contract) × Unit => g.1.2.result
    have all := Describes.follow (next := fun _ => mark t f.result) (after := Rule.value pick) (captureContract ctx.base found)
      old (fun _ _ _ _ h => mark_defines t h.move.ready (Nat.lt_of_lt_of_le bound h.move.size) (fun _ => rfl))
    refine all.congr ?_
    intro σ v ds
    unfold spec
    rw [procedure ordinary (lookup_contract found σ)]
    simp [follow,first,Rule.value,pick,contractAt,and_assoc]
    exact and_comm
  obtain ⟨msg,z,err⟩ := mismatched (t := t) eq q
  rw [err]
  intro σ v ds _ typed
  have h := (procedure ordinary (lookup_contract found σ)).mp typed
  exact eq (by simpa [contract] using h.2.length)


theorem procedure_core (ctx : Input heads q) (available : heads.procedure t) (expected : Option Var)
    (recur : ∀ a ∈ args, Reads heads a) :
    Describes variableRead q (world q) (spec heads.target (.call t args) q.path) (expressionCore (.call t args) expected q) := by
  obtain ⟨f,target,params⟩ := ctx.base.calls t available
  obtain ⟨z,step,preserve,_,run⟩ := invocation (args := args) ctx.ready target expected
  have found : z.signatures[t.text]? = some f := by rw [step.same.signatures]; exact target.2.2
  have done := invokes (ctx.after (erased step)) available.2 found (fun x hit => (params x hit).after step) recur
  rw [same_world step.same,step.same.path] at done
  rw [run]
  exact done.enter step preserve


theorem called (ctx : Input heads q) (use : heads.allowed t) (hint : Option Var)
    (args_ : ∀ a ∈ args, ValueOnly a ∧ Reads heads a) :
    Describes variableRead q (world q) (spec heads.target (.call t args) q.path)
      (expressionCore (.call t args) hint q) := by
  cases hit : heads.target t with
  | none => exact procedure_core ctx ⟨use,hit⟩ hint (fun a mem => (args_ a mem).2)
  | some dest => exact converts ctx use hit (fun a mem => ⟨(args_ a mem).1,(args_ a mem).2.free⟩)

end ViveProofs.Inference.Bodies.Conversions
