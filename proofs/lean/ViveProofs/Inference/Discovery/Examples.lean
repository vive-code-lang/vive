-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Principal

/-! Two calls from the Surface inference guide. With a binder-valued
    result, a known caller result determines an omitted binder input.
    A predicate's fixed Bool result leaves its numeric binder free
    when both actuals are unannotated literals. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem pick_equations (head : Calls.Named lang.calls pick (.template plan))
    (inputs : plan.parameterTypes = #[some boolTy, none]) (out : plan.resultType = none) :
    Value (Contract lang σ) names (.call pick #[.name flag, .name x]) result ↔
      names flag.text = some boolTy ∧ names x.text = some result := by
  rw [value_template head (by simp [inputs])]
  simp [uses, Each, inputs, out, value_name]

theorem less_binder_free (inputs : plan.parameterTypes = #[none, none]) (binder : Ty) :
    uses hs names #[.literal s a, .literal t b] plan binder := by
  simp [uses, Each, inputs, Value.number]

theorem less_result (head : Calls.Named lang.calls less (.template plan))
    (inputs : plan.parameterTypes = #[none, none]) (out : plan.resultType = some boolTy) :
    Value (Contract lang σ) names (.call less #[.literal s a, .literal t b]) result ↔ result = boolTy := by
  rw [value_template head (by simp [inputs])]
  constructor
  · rintro ⟨_, _, r⟩
    simpa [out] using r
  · exact fun r => ⟨.rawWord, less_binder_free inputs _, by simp [out, r]⟩

theorem Satisfies.returns (h : Satisfies q ds σ) (mem : d ∈ ds)
    (body : participant (language (context q)) d = some (#[.ret s (some e)], f)) :
    Value (Contract (language (context q)) σ) (formals f σ) e (σ f.result) := by
  obtain ⟨_, block⟩ := h.2 d mem _ _ body
  cases block with | cons st _ =>
    cases st with | ret value => exact value

/-- For pass(flag,x) -> A { return pick(flag,x); }, the private-input
    pass installs Bool on flag and A on x. The body and its callers use
    one compatible assignment. Extra declarations can be recursive. -/
theorem pick_installed (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (mem : d ∈ ds) (body : participant (language (context q)) d =
      some (#[.ret s (some (.call pick #[.name flag, .name x]))], f))
    (head : Calls.Named (language (context q)).calls pick (.template plan))
    (inputs : plan.parameterTypes = #[some boolTy, none]) (out : plan.resultType = none)
    (flagSlot : parameter f flag.text = some i) (valueSlot : parameter f x.text = some j)
    (openFlag : OpenSlot q i) (openValue : OpenSlot q j) (known : (q.store.typeOf f.result).1 = some a)
    (copyFlag : Copyable q.env boolTy) (copyValue : Copyable q.env a) :
    Obtains q ds i boolTy ∧ Obtains q ds j a := by
  have types (σ) (sat : Satisfies q ds σ) : σ i = boolTy ∧ σ j = a := by
    have equations := (pick_equations head inputs out).mp (sat.returns mem body)
    have result := ((represents_model valid).typeOf f.result a).mp known σ sat.1
    simpa [parameter_read, flagSlot, valueSlot, result] using equations
  exact ⟨(obtains_iff profile valid compatible openFlag (.inl copyFlag)).mpr (fun σ sat => (types σ sat).1),
    (obtains_iff profile valid compatible openValue (.inl copyValue)).mpr (fun σ sat => (types σ sat).2)⟩

end ViveProofs.Inference.Discovery
