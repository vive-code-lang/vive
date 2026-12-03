-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Import.Grammar

/-! The dependency list of a physical document contains each
    authored file import, in order, on its original source row.
    A pre-parsed module supplies its own ordered declarations. -/
namespace ViveProofs.CoreSyntax.Import
open Vive.Source (fileImports FileImport Module Declaration)
open Vive.Source.Comments (hidden)
open Vive.Source.Rows (all Cursor Row)
open File (Authored Document Trace)

theorem fromRow_iff (src : Authored text r) : FileImport.fromRow (hidden text) r = some dep ↔ Written text r dep := by
  unfold FileImport.fromRow
  constructor
  · intro hit
    split at hit
    · rename_i yes
      have clean := (Bool.and_eq_true_iff.mp yes).2
      refine ⟨?_,_,(src.words _).mp rfl,(form_iff _).mp hit⟩
      simpa [←Comments.hidden_iff] using clean
    · cases hit
  · intro w
    have clean : (hidden text).contains r.number = false := Bool.eq_false_iff.mpr
      (fun m => w.1 ((Comments.hidden_iff _).mp m))
    simp only [w.prefix src,clean,Bool.not_false,Bool.and_true,if_true]
    obtain ⟨_,ws,lex,form⟩ := w
    rw [(src.words ws).mpr lex]
    exact (form_iff _).mpr form

inductive Select (read : α → FileImport → Prop) : List α → List FileImport → Prop where
  | nil : Select read [] []
  | skip (h : ∀ dep, ¬read r dep) (tail : Select read rows rest) : Select read (r::rows) rest
  | keep (h : read r dep) (tail : Select read rows rest) : Select read (r::rows) (dep::rest)

private theorem select_iff (pick : α → Option FileImport) (read : α → FileImport → Prop) (rows : List α)
    (one : ∀ r ∈ rows, ∀ d, pick r = some d ↔ read r d) : rows.filterMap pick = deps ↔ Select read rows deps := by
  induction rows generalizing deps with
  | nil =>
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons r rows ih =>
    have first := one r (by simp)
    have rest {ds} := ih (deps := ds) (fun a h => one a (by simp [h]))
    constructor
    · rintro rfl
      cases hit : pick r with
      | none =>
        simp only [List.filterMap_cons,hit]
        exact .skip (by simp [←first,hit]) (rest.mp rfl)
      | some d =>
        simp only [List.filterMap_cons,hit]
        exact .keep ((first d).mp hit) (rest.mp rfl)
    · intro h
      cases h with
      | skip no after =>
        have e : pick r = none := by
          cases hit : pick r with
          | none => rfl
          | some d => exact (no _ ((first _).mp hit)).elim
        simp [e,rest.mpr after]
      | keep some_ after => simp [(first _).mpr some_,rest.mpr after]

theorem filtered (src : Document text rows stop) :
    (fileImports text none).toList = rows.filterMap (FileImport.fromRow (hidden text)) :=
  src.trace.collectWith _ #[]

theorem list_iff (text : String) : (fileImports text none).toList = deps ↔
    ∃ rows stop, Document text rows stop ∧ Select (Written text) rows deps := by
  have gather (rows) (stop) (doc : Document text rows stop) :
      (fileImports text none).toList = deps ↔ Select (Written text) rows deps := by
    rw [filtered doc]
    exact select_iff _ _ _ (fun r mem _ => fromRow_iff (doc.authored (Text.Suffix.start _) r mem))
  constructor
  · intro h
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    exact ⟨rows,stop,doc,(gather _ _ doc).mp h⟩
  · rintro ⟨rows,stop,doc,h⟩
    exact (gather _ _ doc).mpr h

theorem member_iff (text : String) : dep ∈ fileImports text none ↔
    ∃ r, (all text)[dep.line-1]? = some r ∧ Written text r dep := by
  obtain ⟨_,doc⟩ := File.all_iff.mp (rfl : (all text).toList = _)
  rw [←Array.mem_toList]
  rw [filtered doc, List.mem_filterMap]
  constructor
  · rintro ⟨r,mem,hit⟩
    obtain ⟨i,index⟩ := List.getElem?_of_mem mem
    obtain ⟨num,auth⟩ := doc.index index
    have w := (fromRow_iff auth).mp hit
    exact ⟨_,by simpa [w.number,num] using index,w⟩
  · rintro ⟨r,idx,w⟩
    exact ⟨r,List.mem_of_getElem? (by simpa using idx),(fromRow_iff (File.lookup idx).2).mpr w⟩

private theorem sequence (doc : Trace text c rows last) (select : Select (Written text) rows deps) :
    deps.Pairwise (fun a b => a.line < b.line) ∧ ∀ d ∈ deps, c.number < d.line := by
  induction select generalizing c with
  | nil => simp
  | skip _ _ ih =>
    cases doc with
    | step _ eq tail =>
      obtain ⟨ordered,lo⟩ := ih tail
      refine ⟨ordered,fun d mem => ?_⟩
      have := lo d mem
      rw [←eq] at this
      simp only [Row.after,Cursor.row] at this
      omega
  | keep h _ ih =>
    cases doc with
    | step _ eq tail =>
      obtain ⟨ordered,lo⟩ := ih tail
      refine ⟨.cons ?_ ordered,?_⟩
      · simpa only [h.number,Row.after] using lo
      · intro d mem
        rcases List.mem_cons.mp mem with rfl | next
        · rw [h.number,←eq]; exact Nat.lt_succ_self _
        · have := lo _ next
          rw [←eq] at this
          simp only [Row.after,Cursor.row] at this
          omega

theorem ordered (text : String) : (fileImports text none).toList.Pairwise (fun a b => a.line < b.line) := by
  obtain ⟨_,_,doc,g⟩ := (list_iff text).mp rfl
  exact (sequence doc.trace g).1

def Declared (d : Declaration) := Form d.header.number d.words

theorem module_iff (m : Module) : (fileImports text (some m)).toList = deps ↔ Select Declared m.declarations.toList deps := by
  rw [fileImports, Array.toList_filterMap]
  exact select_iff _ _ _ (fun _ _ _ => form_iff _)

end ViveProofs.CoreSyntax.Import
