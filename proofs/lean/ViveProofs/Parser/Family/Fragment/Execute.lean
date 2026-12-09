-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Walk
import ViveProofs.Parser.Family.Fragment.Packing

/-! The shortcut for a file with no fragment calls agrees with
    traversing all its rows. The mask sees the emitted text
    after a declaration expansion and the original input otherwise. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment
open Vive.Surface.Frame.FamilyPass (Prepared)
open CoreSyntax.Comments (Masked)
open Collection (Mask)

def examined (source : String) (p : Prepared) := if p.expanded then joined p.rows.toList else source

theorem comment_mask (h : Pass.Record path src imports p codes) : Mask (commentMask p) (Masked (examined src p)) := by
  obtain ⟨_,_,_,doc⟩ := h
  unfold commentMask examined
  split
  · rw [pack_eq]; exact fun _ => CoreSyntax.Comments.hidden_iff _
  · rw [doc.hidden]; exact fun _ => CoreSyntax.Comments.hidden_rows

def Protected (src : String) (p : Prepared) (i : Nat) :=
  Masked (examined src p) i ∨ (tableMask p (commentMask p)).contains i

theorem mask (h : Pass.Record path src imports p codes) : Mask (hidden p) (Protected src p) := by
  intro i
  unfold hidden Protected
  rw [←comment_mask h i]
  simp only [Std.HashSet.contains_insertMany_list,Bool.or_eq_true]

private theorem copies (idle : (entries fs).isEmpty) (ok : ∀ r ∈ rs, ¬Invokes r) :
    Series path fs m n rs (rs.map Tree.leaf) := by
  induction rs generalizing n with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.forall_mem_cons.mp ok
    apply Series.next _ (ih tail)
    apply Root.leaf
    rintro ⟨_,visible|live⟩
    · exact no visible
    · simp [activeAt,startAt,Active.permit,Std.HashMap.getElem?_of_isEmpty idle] at live

private theorem copied (xs : List ExpandedRow) :
    leaves (xs.map Tree.leaf) = xs ∧ (xs.map Tree.leaf).any Tree.changed = false := by
  induction xs with
  | nil => simp [leaves]
  | cons x xs ih => simp only [List.map_cons,leaves,ih.1,List.any_cons,Tree.changed,ih.2,Bool.false_or,and_self]

def initial (p : Prepared) : Batch := ⟨p.expanded,#[]⟩

theorem execute_eq (path : String) (p : Prepared) :
    execute path p = walk path p p.rows (hidden p) 0 (initial p) := by
  rw [execute]; split
  · rfl
  · rename_i none_
    have idle : (entries p).isEmpty = true := by simp_all [interested]
    have allRows : ∀ r ∈ p.rows.toList, ¬Invokes r := by
      intro r mem yes
      apply none_
      simp only [interested,idle,Bool.not_true,Bool.false_or]
      rw [←Array.any_toList,List.any_eq_true]
      exact ⟨r,mem,invokes_iff.mpr yes⟩
    symm
    refine (walk_iff (mask:=fun k => (hidden p).contains k) (fun _ => Iff.rfl)).mpr
      ⟨_,copies idle allRows,?_⟩
    obtain ⟨output,unchanged⟩ := copied p.rows.toList
    simp [extend,initial,output,unchanged]

def Roots (file src : String) (p : Prepared) :=
  Series file p (Protected src p) 1 p.rows.toList

def Interrupted (file src : String) (p : Prepared) :=
  Failure file p (Protected src p) 1 p.rows.toList

theorem execute_iff (h : Pass.Record path source imports p codes) :
    execute path p = .ok out ↔ ∃ ts, Roots path source p ts ∧ out = extend (initial p) ts := by
  rw [execute_eq,walk_iff (mask h)]
  rfl

theorem interrupted_iff (h : Pass.Record path source imports p codes) :
    execute path p = .error msg ↔ Interrupted path source p msg := by
  rw [execute_eq,failure_iff (mask h)]
  rfl

end Fragment

end ViveProofs.Parser.Family
