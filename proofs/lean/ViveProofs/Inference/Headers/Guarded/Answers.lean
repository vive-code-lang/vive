-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Guarded.Module
import ViveProofs.Inference.Headers.Decide

/-! The installed type at any resolved source position is its
    written type or its eligible type forced by the guarded
    equations. This formula covers different preparations of
    the same declarations, even with different slot numbers. -/

namespace ViveProofs.Inference.Headers.Guarded

open Vive.Surface Vive.Surface.Elaboration
open Unification

def Answer (s : Schema) (ds : Array Decl) (eqs : Equations) := AnswerWith s ds (Determines s ds eqs)

def Answers (s : Schema) (ds : Array Decl) (eqs : Equations) := AnswersWith s ds (Determines s ds eqs)

theorem Recognized.interprets (h : Recognized (schema q) ds eqs) (cat : Catalog q) (tag : Tagged q)
    (model : Compatible (schema q) ds eqs) : Headers.Interprets q ds (Determines (schema q) ds eqs) := by
  intro _ _ _ ref
  exact h.observed cat tag model ref

theorem prepared_inputs (ok : prepare work env ext ts = .ok checker)
    (h : Recognized (specification work env ts) (declarations work) eqs)
    (model : Compatible (specification work env ts) (declarations work) eqs) :
    ∃ z, privateInputs (declarations work) checker.problem = .ok () z ∧
      Answers (specification work env ts) (declarations work) eqs z := by
  rw [←prepared_schema ok] at h model ⊢
  have cat := (prepared ok).catalog
  obtain ⟨_,ans⟩ := (h.interprets cat (prepared_tags ok) model).installed cat
  exact ⟨_,ans⟩

theorem Recognized.supplies (h : Recognized (specification work env ts) (declarations work) eqs)
    (model : Compatible (specification work env ts) (declarations work) eqs) :
    Supplies work env ts (Answer (specification work env ts) (declarations work) eqs) := by
  intro _ _ _ ok run
  obtain ⟨_,read,ans⟩ := prepared_inputs ok h model
  cases (EStateM.Result.ok.inj (read.symm.trans run)).2
  exact ans

/-- Source headers, lexical derivations and compatible guarded equations
    suffice to determine the type of every position at body-check entry. -/
theorem infer_positions (headers : LegalHeaders work env ext)
    (h : Recognized (specification work env ts) (declarations work) eqs)
    (model : Compatible (specification work env ts) (declarations work) eqs) :
    ∃ checker z, prepare work env ext ts = .ok checker ∧ privateInputs (declarations work) checker.problem = .ok () z ∧
      Answers (specification work env ts) (declarations work) eqs z := by
  obtain ⟨c,ok⟩ := (prepare_iff work env ext ts).mpr headers
  obtain ⟨z,run,ans⟩ := prepared_inputs ok h model
  exact ⟨c,z,ok,run,ans⟩

theorem infer_order (headers : LegalHeaders work env ext) (unique : UniqueNames work)
    (order : work.toList.Perm other.toList) (h : Recognized (specification work env ts) (declarations work) eqs)
    (model : Compatible (specification work env ts) (declarations work) eqs) :
    ∃ a b z y, prepare work env ext ts = .ok a ∧ prepare other env ext ts = .ok b ∧
      privateInputs (declarations work) a.problem = .ok () z ∧ privateInputs (declarations other) b.problem = .ok () y ∧
      readPosition z = readPosition y := by
  obtain ⟨a,z,prep,left,ans⟩ := infer_positions headers h model
  have same : ∀ w, w ∈ work ↔ w ∈ other := fun w => by simpa using (order.mem_iff (a := w))
  have hs := headers.reordered order
  have schema_ := specification_same (env := env) (ts := ts) unique same
  have members := declarations_same same
  have pool := models_same (s := specification other env ts) (rules := eqs) members
  simp only [Recognized,schema_,members] at h
  simp only [Compatible,schema_,pool] at model
  obtain ⟨b,y,also,right,ans'⟩ := infer_positions (eqs := eqs) hs h model
  refine ⟨a,b,z,y,prep,also,left,right,?_⟩
  apply read_eq
  intro addr t
  rw [ans addr t,ans' addr t]
  simp only [AnswerWith,Allowed,View,Determines,schema_,members,pool]

end ViveProofs.Inference.Headers.Guarded
