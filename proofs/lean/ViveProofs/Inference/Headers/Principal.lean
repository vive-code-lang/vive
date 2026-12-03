-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Profile
import ViveProofs.Inference.Headers.Origins

/-! A parameter or result is identified by its declaration and source
    position. After header preparation and private discovery, that
    position has its written type, or the eligible type forced by the
    source equations. Reordering declarations can give every slot a
    different cell while preserving all inferred position types. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

def Answer (s : Schema) (ds : Array Decl) (addr : Address) (ty : Ty) :=
  slot s.plans addr = some (some ty) ∨
    (slot s.plans addr = some none ∧ Allowed s ds addr ty ∧ Determines s ds addr ty)

def readPosition (q : Problem) (addr : Address) :=
  (reference q addr).bind fun i => (q.store.typeOf i).1

private theorem initial_iff (catalog : Catalog q) (profile : Discovery.Profile q ds)
    (compatible : ∃ σ, Discovery.Satisfies q ds σ) (initial : raw q.store i = some a) :
    Discovery.Obtains q ds i ty ↔ ty = a := by
  have all (σ) (model : Model q.store σ) := (catalog.frame.assignments σ).mp model i a initial
  constructor
  · intro got
    have forced := Discovery.obtains_sound profile catalog.frame.valid compatible got
    obtain ⟨σ, laws⟩ := compatible
    exact (forced σ laws).symm.trans (all σ laws.1)
  · intro eq
    apply (Discovery.obtains profile catalog.frame.valid compatible).mpr
    exact fun σ m => (all σ m.1).trans eq.symm

theorem slot_iff (catalog : Catalog q) (tag : Tagged q) (model : Recognized (schema q) ds)
    (ref : reference q addr = some i) : Discovery.Obtains q ds i ty ↔ Answer (schema q) ds addr ty := by
  obtain ⟨profile, compatible⟩ := model.profile catalog tag
  have pos : slot (schema q).plans addr = some (raw q.store i) := by
    simp [schema, slot_reference, ref]
  unfold Answer
  rw [pos]
  cases first : raw q.store i with
  | some t =>
    rw [initial_iff catalog profile compatible first]
    simp [eq_comm]
  | none =>
    have open_ := raw_open (catalog.slot_bound ref) first
    have independent := Discovery.independent_of_fixed open_ catalog.frame.roots
    rw [Discovery.independent_iff profile catalog.frame.valid compatible independent, allowed_iff catalog ref first,
      determines_iff catalog ref]
    simp [open_]

def Answers (s : Schema) (ds : Array Decl) (z : Problem) :=
  ∀ addr ty, readPosition z addr = some ty ↔ Answer s ds addr ty

theorem installed (catalog : Catalog q) (tag : Tagged q) (model : Recognized (schema q) ds) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧ Answers (schema q) ds {q with store := s} := by
  obtain ⟨profile, compatible⟩ := model.profile catalog tag
  obtain ⟨s, ok, _⟩ := Discovery.private_inputs profile catalog.frame.valid compatible
  refine ⟨s, ok, ?_⟩
  intro addr t
  change (reference q addr).bind (fun i => (s.typeOf i).1) = some t ↔ _
  cases ref : reference q addr with
  | none => simp [Answer, schema, slot_reference, ref]
  | some i =>
    rw [← slot_iff catalog tag model ref]
    simp [Discovery.Obtains, ok]

def declarations (work : Array Work) := work.map (·.decl)

/-- The specification uses source addresses and published contracts.
    Recognition supplies a compatible ground derivation using the
    unambiguous forms of this profile. The initial frame invariants
    are consequences of the production preparation pass. -/
theorem prepared_inputs (ok : prepare work env ext templates = .ok checker)
    (source : Recognized (specification work env templates) (declarations work)) :
    ∃ z, privateInputs (declarations work) checker.problem = .ok () z ∧
      Answers (specification work env templates) (declarations work) z := by
  rw [← prepared_schema ok] at source ⊢
  obtain ⟨s, both⟩ := installed (prepared ok).catalog (prepared_tags ok) source
  exact ⟨_, both⟩

theorem declarations_same (same : ∀ w, w ∈ work ↔ w ∈ other) (d : Decl) :
    d ∈ declarations work ↔ d ∈ declarations other := by simp only [declarations, Array.mem_map, same]

theorem specification_same (unique : UniqueNames work) (same : ∀ w, w ∈ work ↔ w ∈ other) :
    specification work env ts = specification other env ts := by
  simp only [specification, planned_same unique same]

theorem recognized_same (unique : UniqueNames work) (same : ∀ w, w ∈ work ↔ w ∈ other) :
    Recognized (specification work env ts) (declarations work) ↔
      Recognized (specification other env ts) (declarations other) := by
  simp only [Recognized, specification_same unique same, declarations_same same]

theorem answers_same (unique : UniqueNames work) (same : ∀ w, w ∈ work ↔ w ∈ other) :
    Answer (specification work env ts) (declarations work) addr ty ↔
      Answer (specification other env ts) (declarations other) addr ty := by
  simp only [Answer, Allowed, View, Determines, Models, specification_same unique same, declarations_same same]

/-- Preparing the same distinct declarations in different orders may
    allocate different variable numbers. Every source address has the
    same inferred type on entry to ordinary body checking. -/
theorem prepared_order (ok : prepare work env ext templates = .ok a)
    (also : prepare other env ext templates = .ok b) (unique : UniqueNames work)
    (same : ∀ w, w ∈ work ↔ w ∈ other) (model : Recognized (specification work env templates) (declarations work)) :
    ∃ z y, privateInputs (declarations work) a.problem = .ok () z ∧
      privateInputs (declarations other) b.problem = .ok () y ∧ readPosition z = readPosition y := by
  obtain ⟨z, left, ans⟩ := prepared_inputs ok model
  obtain ⟨y, right, next⟩ := prepared_inputs also ((recognized_same unique same).mp model)
  refine ⟨z, y, left, right, ?_⟩
  funext addr
  have eqv (t) : readPosition z addr = some t ↔ readPosition y addr = some t := by
    rw [ans, next]
    exact answers_same unique same
  cases p : readPosition z addr with
  | some t => exact ((eqv t).mp p).symm
  | none =>
    cases v : readPosition y addr with
    | none => rfl
    | some t => cases p.symm.trans ((eqv t).mpr v)

end ViveProofs.Inference.Headers
