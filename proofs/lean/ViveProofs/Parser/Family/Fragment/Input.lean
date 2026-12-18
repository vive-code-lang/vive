-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Series
import ViveProofs.Parser.Family.Pass.Document
import ViveProofs.Parser.Family.Fragment.Packing

/-! The shortcut for a file with no fragment calls agrees with
    traversing all its rows. Only catalog members and literal
    table cells are protected from fragment invocation. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyFragment (Active Batch invokes)

namespace Fragment
open Vive.Surface.Frame.FamilyPass (Prepared)
open Collection (Mask)

def hidden (p : Prepared) := (Vive.Source.Rows.fragmentSites p.rows ExpandedRow.text).mask

def Protected (p : Prepared) (i : Nat) := i ∈ (Vive.Source.Rows.fragmentSites p.rows ExpandedRow.text).literals

theorem mask (p : Prepared) : Mask (hidden p) (Protected p) := by
  intro i
  simp [hidden,Protected,Vive.Source.Rows.FragmentSites.mask]

private theorem copies (ok : ∀ r ∈ rs, ¬Invokes r) :
    Series path fs m n rs (rs.map Tree.leaf) := by
  induction rs generalizing n with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨no,tail⟩ := List.forall_mem_cons.mp ok
    apply Series.next _ (ih tail)
    apply Root.leaf
    exact fun yes => no yes.2

private theorem copied (xs : List ExpandedRow) :
    leaves (xs.map Tree.leaf) = xs ∧ (xs.map Tree.leaf).any Tree.changed = false := by
  induction xs with
  | nil => simp [leaves]
  | cons x xs ih => simp only [List.map_cons,leaves,ih.1,List.any_cons,Tree.changed,ih.2,Bool.false_or,and_self]

def initial (p : Prepared) : Batch := ⟨p.expanded,#[]⟩

def inputs (file : String) (p : Prepared) :=
  Vive.Surface.Frame.FamilyFragment.Invocation.grouped file p.rows.toList (hidden p).contains

def Roots (file : String) (p : Prepared) :=
  Series file p (Protected p) 1 (inputs file p)

def Interrupted (file : String) (p : Prepared) :=
  Failure file p (Protected p) 1 (inputs file p)

def interested (p : Prepared) := p.rows.any invokes

theorem idle (no : ¬interested p) :
    ∃ ts, Roots path p ts ∧ extend (initial p) ts = ⟨p.expanded,p.rows⟩ := by
  have allRows : ∀ r ∈ p.rows.toList, ¬Invokes r := by
    intro r mem yes
    apply no
    unfold interested
    rw [←Array.any_toList,List.any_eq_true]
    exact ⟨r,mem,invokes_iff.mpr yes⟩
  have quiet : inputs path p = p.rows.toList := grouped_idle fun r mem yes => allRows r mem (invokes_iff.mp yes)
  unfold Roots
  rw [quiet]
  refine ⟨_,copies allRows,?_⟩
  obtain ⟨output,unchanged⟩ := copied p.rows.toList
  simp [extend,initial,output,unchanged]

end Fragment

end ViveProofs.Parser.Family
