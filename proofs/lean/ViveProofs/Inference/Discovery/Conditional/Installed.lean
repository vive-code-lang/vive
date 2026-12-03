-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Conditional.Module
import ViveProofs.Inference.Discovery.Principal

/-! An eligible private signature slot receives exactly the type
    forced by the guarded source equations. With an independent
    slot, this criterion also characterizes eligibility itself.
    Ineligible or ambiguous holes retain their initial freedom. -/

namespace ViveProofs.Inference.Discovery.Conditional

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

theorem ModelSet.installed (m : ModelSet q ds rules σ) :
    Installed q ds (Forced (ModelSet q ds rules)) σ :=
  ⟨(closed _ _ _).initial σ m,fun _ _ _ _ each => each σ m⟩

theorem private_inputs (profile : Profile q ds rules) (valid : Valid q.store) (ok : ExistsModel (ModelSet q ds rules)) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧ s.size = q.store.size ∧
      Represents s (Installed q ds (Forced (ModelSet q ds rules))) :=
  install_model valid (closed _ _ _).initial (profile.exact valid.bounded ok)

theorem obtains (profile : Profile q ds rules) (valid : Valid q.store) (ok : ExistsModel (ModelSet q ds rules)) :
    Obtains q ds i t ↔ Forced (Installed q ds (Forced (ModelSet q ds rules))) i t :=
  obtains_model valid (closed _ _ _).initial (profile.exact valid.bounded ok)

theorem obtains_iff (profile : Profile q ds rules) (valid : Valid q.store) (ok : ExistsModel (ModelSet q ds rules))
    (slot : OpenSlot q i) (allowed : Permits q ds i t) : Obtains q ds i t ↔ Forced (ModelSet q ds rules) i t := by
  rw [obtains profile valid ok]
  exact ⟨fun forced σ m => forced σ m.installed,fun fixed _ found => found.2 i t slot allowed fixed⟩

theorem independent_iff (profile : Profile q ds rules) (valid : Valid q.store) (ok : ExistsModel (ModelSet q ds rules))
    (indep : Independent q.store i) :
    Obtains q ds i t ↔ OpenSlot q i ∧ Permits q ds i t ∧ Forced (ModelSet q ds rules) i t := by
  constructor
  · intro found
    have fixed := (obtains profile valid ok).mp found
    obtain ⟨σ,m⟩ := ok
    exact Installed.required fixed ⟨σ,m.installed⟩ indep
  · rintro ⟨slot,allowed,forced⟩
    exact (obtains_iff profile valid ok slot allowed).mpr forced

theorem inputs_order (profile : Profile q ds rules) (valid : Valid q.store)
    (ok : ExistsModel (ModelSet q ds rules)) (members : ∀ d, d ∈ ds ↔ d ∈ es) :
    Obtains q ds i ty ↔ Obtains q es i ty := by
  have eq : ModelSet q ds rules = ModelSet q es rules := same members
  rw [obtains profile valid ok,obtains (profile.reorder members) valid (eq ▸ ok),eq]
  simp only [Forced,Installed,Permits,ViewInput,members]

end ViveProofs.Inference.Discovery.Conditional
