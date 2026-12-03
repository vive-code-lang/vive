-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Profile
import ViveProofs.Inference.Headers.Selection

/-! A parameter or result is identified by its declaration and source
    position. After header preparation and private discovery, that
    position has its written type, or the eligible type forced by the
    source equations. Reordering declarations can give every slot a
    different cell while preserving all inferred position types. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

def Answer (s : Schema) (ds : Array Decl) := AnswerWith s ds (Determines s ds)

def Answers (s : Schema) (ds : Array Decl) := AnswersWith s ds (Determines s ds)

theorem Recognized.interprets (h : Recognized (schema q) ds) (cat : Catalog q) (tag : Tagged q) :
    Interprets q ds (Determines (schema q) ds) := by intro _ _ _ ref; exact h.observed cat tag ref

theorem slot_iff (catalog : Catalog q) (tag : Tagged q) (model : Recognized (schema q) ds)
    (ref : reference q addr = some i) : Discovery.Obtains q ds i ty ↔ Answer (schema q) ds addr ty :=
  (model.interprets catalog tag).position catalog ref

theorem installed (catalog : Catalog q) (tag : Tagged q) (model : Recognized (schema q) ds) :
    ∃ s, privateInputs ds q = .ok () {q with store := s} ∧ Answers (schema q) ds {q with store := s} :=
  (model.interprets catalog tag).installed catalog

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

/-- Interpret all positions at the start of the ordinary body pass. -/
def Supplies (work : Array Work) (env : TypeEnv) (ts : Templates) (answer : Address → Ty → Prop) :=
  ∀ ⦃ext checker z⦄, prepare work env ext ts = .ok checker → privateInputs (declarations work) checker.problem = .ok () z →
    ∀ addr t, readPosition z addr = some t ↔ answer addr t

theorem Recognized.supplies (h : Recognized (specification work env ts) (declarations work)) :
    Supplies work env ts (Answer (specification work env ts) (declarations work)) := by
  intro _ _ _ ok run
  obtain ⟨_,read,ans⟩ := prepared_inputs ok h
  cases (EStateM.Result.ok.inj (read.symm.trans run)).2
  exact ans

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
  simp only [Answer, AnswerWith, Allowed, View, Determines, Models, specification_same unique same, declarations_same same]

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
  apply read_eq
  intro addr t
  exact (ans addr t).trans ((answers_same unique same).trans (next addr t).symm)

end ViveProofs.Inference.Headers
