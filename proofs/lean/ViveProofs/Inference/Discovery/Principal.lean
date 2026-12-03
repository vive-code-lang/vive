-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Install
import ViveProofs.Inference.Discovery.Forwarding

/-! The result of the production private-input pass is characterized
    by source equations and eligibility. Each eligible slot obtains
    its type exactly when every compatible source assignment fixes it.
    In the absence of earlier links an ineligible hole stays open. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

def Forced (q : Problem) (ds : Array Decl) (i : Var) (ty : Ty) :=
  ∀ σ, Satisfies q ds σ → σ i = ty

def Obtains (q : Problem) (ds : Array Decl) (i : Var) (ty : Ty) :=
  ∃ z, privateInputs ds q = .ok () z ∧ (z.store.typeOf i).1 = some ty

theorem OpenSlot.bound (h : OpenSlot q i) : i < q.store.size := h.choose

theorem Satisfies.installed (h : Satisfies q ds σ) : Installed q ds (Forced q ds) σ :=
  ⟨h.1, fun _ _ _ _ forced => forced σ h⟩

/-- Convert any exact interpretation of private discovery into
    the store actually returned after the eligibility filter. -/
theorem install_model (valid : Valid q.store) (base : Conditional.Implies models (Model q.store))
    (res : Conditional.Resolution q.store.size models (discover q ds)) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧ s.size = q.store.size ∧
      Represents s (Installed q ds (Conditional.Forced models)) := by
  have transfer := (privateInputs_correct valid ds).congr (r := Installed q ds (Conditional.Forced models)) (by
    intro σ
    have eqv (i ty) (slot : OpenSlot q i) : Report (discover q ds) i ty ↔ Conditional.Forced models i ty :=
      res.principal slot.bound ty
    exact ⟨fun ⟨sat, extra⟩ => ⟨sat, fun i t slot allow forced => extra i t slot allow ((eqv _ _ slot).mpr forced)⟩,
      fun ⟨sat, extra⟩ => ⟨sat, fun i t slot allow got => extra i t slot allow ((eqv _ _ slot).mp got)⟩⟩)
  let σ := (discover q ds).resolve (fun _ => .rawWord)
  have model : models σ := res.sound σ (resolve_fits ..)
  have ready : Installed q ds (Conditional.Forced models) σ :=
    ⟨base σ model,fun _ _ _ _ forced => forced σ model⟩
  obtain ⟨z, eq⟩ := transfer.success_iff.mpr ⟨σ, ready⟩
  rw [eq] at transfer
  exact ⟨z.store, by rw [eq, ← transfer.1], transfer.2⟩

theorem obtains_model (valid : Valid q.store) (base : Conditional.Implies models (Model q.store))
    (res : Conditional.Resolution q.store.size models (discover q ds)) :
    Obtains q ds i t ↔ ∀ σ, Installed q ds (Conditional.Forced models) σ → σ i = t := by
  obtain ⟨s, ok, _, rep⟩ := install_model valid base res
  simp only [Obtains, ok, EStateM.Result.ok.injEq, true_and, exists_eq_left']
  exact rep.typeOf i t

theorem private_inputs (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧ s.size = q.store.size ∧
      Represents s (Installed q ds (Forced q ds)) :=
  install_model valid (fun _ h => h.1) (module_exact profile valid.bounded compatible).resolution

theorem obtains (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ) :
    Obtains q ds i t ↔ ∀ σ, Installed q ds (Forced q ds) σ → σ i = t :=
  obtains_model valid (fun _ h => h.1) (module_exact profile valid.bounded compatible).resolution

theorem obtains_sound (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (found : Obtains q ds i t) : Forced q ds i t :=
  fun σ model => (obtains profile valid compatible).mp found σ model.installed

/-- An open copyable or eligible view slot has the type read by the
    next compiler phase exactly when the source equations force it. -/
theorem obtains_iff (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (slot : OpenSlot q i) (allowed : Permits q ds i t) : Obtains q ds i t ↔ Forced q ds i t :=
  ⟨obtains_sound profile valid compatible, fun forced => (obtains profile valid compatible).mpr
    fun _ sat => sat.2 i t slot allowed forced⟩

def reset (σ : Assignment) (i : Var) (t : Ty) : Assignment := fun j => if j = i then t else σ j
def Independent (s : Store) (i : Var) := ∀ σ, Model s σ → ∀ t, Model s (reset σ i t)

/-- Frames constructed by allocating formals have only roots. Changing
    one unannotated slot in such a frame preserves its other annotations. -/
theorem independent_of_fixed (slot : OpenSlot q i) (roots : ∀ v, Fixed q.store.forest.nodes v) :
    Independent q.store i := by
  intro σ model t
  constructor
  · intro j k path
    rw [path.unique (.root (roots j))]
  · intro k ty root hit
    by_cases e : k = i
    · subst k
      obtain ⟨b, no⟩ := slot
      simp [Unification.cell, b, no] at hit
    · exact (if_neg e).trans (model.typed root hit)

theorem Installed.required (all : ∀ σ, Installed q ds chosen σ → σ i = t)
    (exists_ : ∃ σ, Installed q ds chosen σ) (independent : Independent q.store i) :
    OpenSlot q i ∧ Permits q ds i t ∧ chosen i t := by
  obtain ⟨σ, model⟩ := exists_
  have actual := all σ model
  by_cases has : ∃ u, OpenSlot q i ∧ Permits q ds i u ∧ chosen i u
  · obtain ⟨u, slot, allow, forced⟩ := has
    have eq := actual.symm.trans (model.2 _ _ slot allow forced)
    exact eq.symm ▸ And.intro slot ⟨allow, forced⟩
  · have arbitrary (u : Ty) : u = t := by
      have changed : Installed q ds chosen (reset σ i u) := by
        refine ⟨independent σ model.1 u, ?_⟩
        intro j v slot allow forced
        by_cases e : j = i
        · subst j
          exact (has ⟨v, slot, allow, forced⟩).elim
        · exact (if_neg e).trans (model.2 _ _ slot allow forced)
      simpa [reset] using all _ changed
    cases (arbitrary .text).trans (arbitrary .rawWord).symm

/-- When the initial slot is independent, obtaining a type implies
    that this slot itself met the source eligibility conditions. -/
theorem independent_iff (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (independent : Independent q.store i) :
    Obtains q ds i t ↔ OpenSlot q i ∧ Permits q ds i t ∧ Forced q ds i t := by
  constructor
  · intro found
    have req := (obtains profile valid compatible).mp found
    obtain ⟨σ, sat⟩ := compatible
    exact Installed.required req ⟨σ, sat.installed⟩ independent
  · rintro ⟨slot, allow, forced⟩
    exact (obtains_iff profile valid compatible slot allow).mpr forced

theorem resource_input_iff (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (slot : OpenSlot q i) (independent : Independent q.store i) (resource : ¬Copyable q.env ty) :
    Obtains q ds i ty ↔ ViewInput q ds i ∧ Retained q.env ty ∧ Forced q ds i ty := by
  rw [independent_iff profile valid compatible independent]
  simp [Permits, resource, slot, and_assoc]

theorem inputs_order_independent (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (members : ∀ d, d ∈ ds ↔ d ∈ es) : Obtains q ds i ty ↔ Obtains q es i ty := by
  have shape : Profile q es := ⟨profile.headers, fun d mem => profile.script d ((members d).mpr mem)⟩
  have model : ∃ σ, Satisfies q es σ := by simpa only [Satisfies, Solution, All, members] using compatible
  rw [obtains profile valid compatible, obtains shape valid model]
  simp only [Installed, Permits, ViewInput, Forced, Satisfies, Solution, All, members]

/-- A typed result fixes a private input through any number of aliases.
    The actual private-input pass installs the type on the original slot. -/
theorem input_from_return (profile : Profile q ds) (valid : Valid q.store) (compatible : ∃ σ, Satisfies q ds σ)
    (path : Forward (language (context q)) ds f i none) (known : (q.store.typeOf f.result).1 = some t)
    (slot : OpenSlot q i) (allowed : Permits q ds i t) : Obtains q ds i t :=
  (obtains_iff profile valid compatible slot allowed).mpr fun σ model =>
    (show σ i = σ f.result from path.reaches model.2).trans
      (((represents_model valid).typeOf f.result t).mp known σ model.1)

end ViveProofs.Inference.Discovery
