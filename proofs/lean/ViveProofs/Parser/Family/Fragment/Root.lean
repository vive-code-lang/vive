-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Total

/-! The emitted source is scanned for root calls. A row hidden
    by a multiline comment is copied directly. A visible call
    starts a fresh enclosing path and emits its tree's leaves. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyFragment (Active Batch)

namespace Fragment

def activeAt (fs : Context) (i : Nat) : Active :=
  {root := i,assembly := (Vive.Source.Rows.fragmentSites fs.rows ExpandedRow.text).assembly.contains i}

def Trigger (masked : Prop) (r : ExpandedRow) := ¬masked ∧ Invokes r

def Tree.changed : Tree → Bool
  | .branch .. => true
  | .leaf .. => false

inductive Root (path : String) (fs : Context) (i : Nat) (masked : Prop) (r : ExpandedRow) : Tree → Prop
  | leaf (copy : ¬Trigger masked r) : Root path fs i masked r (.leaf r)
  | branch (visible : ¬masked) (ready : Ready path fs r (activeAt fs i) u kids)
      (forest : Forest path fs (under (Active.enter (activeAt fs i) r u) kids) ts) : Root path fs i masked r (.branch r u ts)

theorem Root.row (h : Root path fs i mask r t) : t.row = r := by cases h <;> rfl

theorem Root.changed (h : Root path fs i mask r t) : t.changed ↔ Trigger mask r := by
  cases h with
  | leaf copy => simp [Tree.changed,copy]
  | branch show_ ready => simp [Tree.changed,Trigger,show_,ready.1]

theorem Root.visible (h : Root path fs i mask r t) (live : ¬mask) : Forest path fs [(r,(activeAt fs i))] [t] := by
  cases h with
  | leaf copy => exact .leaf (fun yes => copy ⟨live,yes⟩) .empty
  | branch _ ok forest => exact .branch ok forest .empty

theorem Root.hidden (h : Root path fs i mask r t) (hidden_ : mask) : t = .leaf r := by
  cases h with
  | leaf => rfl
  | branch show_ => contradiction

theorem Root.unique (h : Root path fs i mask r t) (k : Root path fs i mask r u) : t = u := by
  by_cases vis : mask
  · exact (h.hidden vis).trans (k.hidden vis).symm
  · simpa using (h.visible vis).unique (k.visible vis)

def extend (out : Batch) (ts : List Tree) : Batch :=
  ⟨out.expanded || ts.any Tree.changed,out.rows ++ (leaves ts).toArray⟩

@[simp] theorem extend_empty : extend b [] = b := by simp [extend,leaves]

def Problem (path : String) (fs : Context) (i : Nat) (mask : Prop) (r : ExpandedRow) (msg : String) :=
  Trigger mask r ∧ Rejected path fs [(r,(activeAt fs i))] msg

theorem rootOutcome (path : String) (fs : Context) (i : Nat) (mask : Prop) (r : ExpandedRow) :
    (∃ t, Root path fs i mask r t) ∨ ∃ msg, Problem path fs i mask r msg := by
  by_cases active : Trigger mask r
  · rcases single path fs r (activeAt fs i) with ⟨t,tree⟩ | ⟨msg,bad⟩
    · cases tree with
      | leaf no => exact (no active.2).elim
      | branch ready kids => exact .inl ⟨_,.branch active.1 ready kids⟩
    · exact .inr ⟨msg,active,bad⟩
  · exact .inl ⟨_,.leaf active⟩

end Fragment

end ViveProofs.Parser.Family
