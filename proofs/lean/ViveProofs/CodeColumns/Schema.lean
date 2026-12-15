-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Cells

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Source (Declaration)

def Schema (d : Declaration) (fields : List String) : Prop :=
  d.header.words.head? = some "codes" ∧ ∃ row, d.body[0]? = some row ∧
    row.words = "columns" :: fields ∧ fields.any (·.contains ':')

theorem schema_iff (d : Declaration) : schema? d = some fields ↔ Schema d fields := by
  unfold schema? Schema
  by_cases codes : d.header.words.head? = some "codes"
  · simp only [codes, beq_self_eq_true, true_and,guard,↓reduceIte,pure_bind]
    cases d.body[0]? with
    | none => simp
    | some row =>
      simp only [bind,Option.bind]
      split
      · rename_i cols shape
        cases found : cols.any (·.contains ':')
        · simp only [shape,found,Bool.false_eq_true,↓reduceIte]
          constructor
          · intro bad; contradiction
          · rintro ⟨_,e,eq,pass⟩
            cases e
            cases List.cons.inj (shape.symm.trans eq) |>.2
            rw [found] at pass
            contradiction
        · simp only [shape,found,↓reduceIte]
          simp [shape]
          intro eq
          subst fields
          simpa using found
      · rename_i invalid
        simp
        exact fun eq => (invalid _ eq).elim
  · simp [codes,guard]
    intro bad; contradiction

theorem vocabulary_names (h : Schema d cols) :
    Codes.names (vocabulary d).body = (d.body.toList.drop 1).flatMap (fun row => row.words.take 1) := by
  have tail : (d.body.extract 1 d.body.size).toList = d.body.toList.drop 1 := by
    rw [Array.toList_extract,List.extract]
    apply List.take_of_length_le
    simp
  simp only [vocabulary,(schema_iff d).mpr h,Option.isNone_some,Bool.false_eq_true,↓reduceIte,
    Codes.names]
  rw [Array.foldl,Array.foldlM_start_stop,←Array.foldl,Array.emptyWithCapacity_eq,←Array.map_eq_foldl,Array.toList_map,tail,List.flatMap_map]
  rfl

def Dense (g : CodeGroup) : Prop := ∀ i (h : i < g.members.size), g.members[i].2 = i

private theorem indices (xs : List ((String × Nat) × Nat)) :
    xs.foldlM (fun state (m,i) => header.check locate state i m) d = .ok out ↔
      out = d ∧ ∀ p ∈ xs, p.1.2 = p.2 := by
  induction xs with
  | nil => simp [pure,Except.pure,eq_comm]
  | cons p xs ih =>
    rcases p with ⟨m,i⟩
    simp only [List.foldlM_cons,List.forall_mem_cons]
    rw [header.check]
    by_cases eq : m.2 = i <;>
      simp [eq,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind,ih]

theorem header_iff (g : CodeGroup) (h : Schema d fields) :
    header g d locate = .ok out ↔ out = d ∧ Dense g := by
  simp only [header,(schema_iff d).mpr h,Option.isNone_some,Bool.false_eq_true,↓reduceIte,pure_bind,
    Vive.Analysis.Indexed.foldlArrayM,indices]
  refine and_congr_right fun _ => ?_
  constructor
  · intro ok i hi
    exact ok (g.members[i],i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
  · rintro ok ⟨m,i⟩ hit
    have found : g.members[i]? = some m := by simpa using List.mem_zipIdx_iff_getElem?.mp hit
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact ok i hi

end ViveProofs.CodeColumns
