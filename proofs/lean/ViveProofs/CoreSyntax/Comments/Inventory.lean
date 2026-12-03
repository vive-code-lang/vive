-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Ranges

/-! The file scan records the block comments of declaration templates
    and fragment calls in lexical order. Rows already covered by a
    multiline comment leave the inventory untouched. -/
namespace ViveProofs.CoreSyntax.Comments
open Vive.Source.Comments (plan step Region State)
open Vive.Source.Rows (Row)
open Vive.Surface.Lexer (BlockRange LineInfo lineInfo mayOpenBlock)
open File (Authored Document Stream)
open Text (Suffix)

def kept (reg : Region) (r : Row) (info : LineInfo) :=
  if (plan reg r).mask then info.blocks.toList else []

inductive Recorded (s : String) : Region → Nat → List Row → List BlockRange → Prop
  | done : Recorded s reg k [] []
  | covered (tail : Recorded s reg k rows spans) : Recorded s reg (k+1) (row::rows) spans
  | outside (off : (plan reg row).scan = false) (tail : Recorded s (plan reg row).region 0 rows spans) :
      Recorded s reg 0 (row::rows) spans
  | seen (on : (plan reg row).scan) (info_ : Observed s row (plan reg row).region.table info)
      (tail : Recorded s ((plan reg row).region.after info) info.count rows spans) :
      Recorded s reg 0 (row::rows) (kept reg row info ++ spans)

private theorem collect (rows : List Row) (all : ∀ r ∈ rows, Authored text r) (s : State) :
    ∃ xs, Recorded text s.region s.remaining rows xs ∧ (rows.foldl step s).blocks.toList = s.blocks.toList ++ xs := by
  induction rows generalizing s with
  | nil => exact ⟨[],.done,by simp⟩
  | cons r rows ih =>
    obtain ⟨auth,tail⟩ := List.forall_mem_cons.mp all
    rw [List.foldl_cons]
    obtain ⟨xs,read,eq⟩ := ih tail (step s r)
    rw [eq]
    cases k : s.remaining with
    | succ n => simp [step,k] at read ⊢; exact .covered read
    | zero =>
      cases choice : (plan s.region r).scan
      · simp [step,k,choice] at read ⊢; exact .outside choice read
      · have info := (observed_iff (table:=(plan s.region r).region.table) auth).mpr rfl
        simp only [step,k,Nat.lt_irrefl,choice,↓reduceIte] at read ⊢
        refine ⟨_,.seen choice info read,?_⟩
        cases m : (plan s.region r).mask <;> simp [kept,m]

theorem Recorded.unique (a : Recorded s reg k rows xs) (b : Recorded s reg k rows ys)
    (all : ∀ r ∈ rows, Authored s r) : xs=ys := by
  induction a generalizing ys with
  | done => cases b; rfl
  | covered _ ih =>
    cases b with
    | covered next_ => exact ih next_ (List.forall_mem_cons.mp all).2
  | outside no _ ih =>
    cases b with
    | outside _ next_ => exact ih next_ (List.forall_mem_cons.mp all).2
    | seen yes => rw [no] at yes; contradiction
  | seen yes info _ ih =>
    obtain ⟨auth,rest⟩ := List.forall_mem_cons.mp all
    cases b with
    | outside no => rw [no] at yes; contradiction
    | seen _ other tail =>
      cases ((observed_iff auth).mp info).symm.trans ((observed_iff auth).mp other)
      rw [ih tail rest]

def Inventory (text : String) (spans : List BlockRange) :=
  (¬Opener text.toList ∧ spans = []) ∨
    (Opener text.toList ∧ ∃ rows stop, Document text rows stop ∧ Recorded text .core 0 rows spans)

theorem inventory_iff : (Vive.Source.Comments.inspect text).blocks.toList = spans ↔ Inventory text spans := by
  have has := opener_iff text
  unfold Vive.Source.Comments.inspect Inventory
  by_cases h : Opener text.toList
  · rw [if_pos (has.mpr h),←Array.foldl_toList]
    obtain ⟨rows,stop,doc⟩ := Document.exists text
    have all := Stream.authored doc (Suffix.start text)
    obtain ⟨xs,trace,eq⟩ := collect rows all {}
    rw [doc.all,eq]
    constructor
    · rintro rfl; exact .inr ⟨h,_,_,doc,trace⟩
    · rintro (⟨no,_⟩ | ⟨_,_,_,other,seen⟩)
      · contradiction
      · rw [←other.all,doc.all] at seen
        exact trace.unique seen all
  · rw [if_neg (mt has.mp h)]
    simp only [h,not_false_eq_true,true_and,false_and,or_false]
    exact eq_comm

end ViveProofs.CoreSyntax.Comments
