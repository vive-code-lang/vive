-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CodeColumns.Cells

namespace ViveProofs.CodeColumns
open Vive.Surface.Frame
open Vive.Surface.Frame.CodeColumns
open Vive.Core.Result (bind_ok)

open Vive.Source (Declaration Line)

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
    Codes.names,Array.toList_map,tail,List.flatMap_map]
  rfl

def Dense (g : CodeGroup) : Prop := ∀ i (h : i < g.members.size), g.members[i].2 = i

private def okAt (g : CodeGroup) (i : Nat) := g.members[i]?.map Prod.snd == some i

private theorem at_index (g : CodeGroup) (i : Nat) (h : i < g.members.size) :
    (g.members[i].2 == i) = okAt g i := by
  simp [okAt,Array.getElem?_eq_getElem h]

private def checkIndex (g : CodeGroup) (d : Declaration) (locate : Line → Line) (i : Nat) : Except String Unit :=
  if okAt g i then pure ()
  else invalidCodeRow (locate d.body[i+1]!) "code columns use dense row numbers. Put a sparse wire code in a column"

private theorem header_eq (g : CodeGroup) (h : Schema d fields) :
    header g d locate = (do
      for i in List.range g.members.size do checkIndex g d locate i
      return d) := by
  simp only [header,(schema_iff d).mpr h, Option.isNone_some,Bool.false_eq_true,↓reduceIte,pure_bind,
    at_index,Std.Range.forIn'_eq_forIn'_range']
  simp only [checkIndex, List.range_eq_range']
  have len : ([:g.members.size] : Std.Range).size = g.members.size := by simp [Std.Range.size]
  simp only [len]
  congr 3
  funext i _ _
  dsimp only
  split <;> rfl

private theorem indices (xs : List Nat) :
    (do
      for i in xs do checkIndex g d locate i
      return d) = Except.ok out ↔ out = d ∧ ∀ i ∈ xs, okAt g i := by
  induction xs with
  | nil => simp [pure,Except.pure,bind,Except.bind]; exact eq_comm
  | cons i xs ih =>
    simp only [List.forIn_cons,List.forall_mem_cons]
    cases here : okAt g i
    · simp [checkIndex,here,invalidCodeRow,Vive.Surface.failAt,bind,Except.bind]
    · simpa [checkIndex,here] using ih

theorem header_iff (g : CodeGroup) (h : Schema d fields) :
    header g d locate = .ok out ↔ out = d ∧ Dense g := by
  rw [header_eq g h,indices]
  unfold Dense
  simp only [List.mem_range]
  refine and_congr_right fun _ => ?_
  exact ⟨fun indexed i bound => eq_of_beq ((at_index g i bound).symm ▸ indexed i bound),
    fun numbered i bound => (at_index g i bound) ▸ (beq_iff_eq.mpr (numbered i bound))⟩

end ViveProofs.CodeColumns
