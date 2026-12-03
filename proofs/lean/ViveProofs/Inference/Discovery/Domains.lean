-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Heads

/-! A record names its own nominal type and fixes the types of its
    ordered fields. A conversion names its result and leaves the
    operand type to its other uses during private discovery. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

private theorem plan_record (field : String × Ty) :
    Plan lang keys n (@recordArg old) (fun p _ => p.2) field := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro a gen q ins _
  have v := gen.freshRead ins (some field.2) false
  exact ⟨v.discard.congr (by simp [FromAnchor]), v.locals⟩

theorem handles_record (head : Calls.Named lang.calls name (.record ty))
    (arity : args.size = (lang.calls.env.fields ty).size) (children : ∀ a ∈ args, Generates lang keys a) :
    Handles lang keys (.record ty) (.call name args) args := by
  intro old q ins expected slot
  let fields := lang.calls.env.fields ty
  change Reads _ (fixed ty expected (recordArgs args fields q).2) _
  rw [recordArgs_sequence]
  obtain ⟨ok, same⟩ := sequence_establishes (xs := args.toList) (ys := fields.toList) ins (by simpa using children)
    (fun p _ => plan_record p)
  exact (ok.finish same slot ty).congr (by
    intro σ t
    simp only [wanted, value_record head arity]
    rfl)

private theorem perform_conversions (env : TypeEnv) (ty : Ty) (xs : Array Expr) (expected : Option Var)
    (q : Snapshot old) : perform env (.conversion ty) xs expected q =
      fixed ty expected (Traversal.sequence (fun a => discard (probe a)) xs.toList q).2 := by
  rw [← Traversal.forIn_sequence]
  rfl

private theorem perform_conversion (env : TypeEnv) (ty : Ty) (a : Expr) (expected : Option Var) (q : Snapshot old) :
    perform env (.conversion ty) #[a] expected q = fixed ty expected (probe a none false q).2 := by
  rw [perform_conversions]
  rfl

theorem handles_conversion (head : Calls.Named lang.calls name (.conversion ty)) (arg : Generates lang keys a) :
    Handles lang keys (.conversion ty) (.call name #[a]) #[a] := by
  intro old q ins expected slot
  rw [perform_conversion]
  have child := arg q ins none (by simp [Allocated]) false
  exact (child.discard.finish child.locals slot ty).congr (by
    intro σ t
    simp [wanted, value_conversion head, Matches])

end ViveProofs.Inference.Discovery
