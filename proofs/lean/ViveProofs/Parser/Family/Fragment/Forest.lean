-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Children

/-! A declarative expansion tree has one node for each actual
    fragment call, carrying its defining template and arguments.
    Children are its substituted rows in lexical order. Leaves
    spell the final result from left to right. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

inductive Tree where
  | leaf (row : ExpandedRow)
  | branch (row : ExpandedRow) (use : Use) (children : List Tree)

def Tree.row : Tree → ExpandedRow
  | .leaf r | .branch r .. => r

def leaves : List Tree → List ExpandedRow
  | [] => []
  | .leaf r :: ts => r :: leaves ts
  | .branch _ _ nested :: ts => leaves nested ++ leaves ts
termination_by ts => sizeOf ts

theorem leaves_append (xs ys : List Tree) : leaves (xs++ys) = leaves xs ++ leaves ys := by
  induction xs with
  | nil => simp [leaves]
  | cons x xs ih => cases x <;> simp [leaves,ih]

def Ready (path : String) (fs : DeclarationFamilies) (r : ExpandedRow) (active : List String) (u : Use)
    (kids : List ExpandedRow) :=
  Invokes r ∧ Call path fs r active u ∧ Output.Instance u (indentation r) kids

theorem Ready.unique (h : Ready path fs r a u xs) (k : Ready path fs r a v ys) : u = v ∧ xs = ys := by
  have eq := h.2.1.unique k.2.1
  subst v
  exact ⟨rfl,h.2.2.unique k.2.2 (Output.Reader.unique Output.named_row)⟩

inductive Forest (path : String) (fs : DeclarationFamilies) : List Pending → List Tree → Prop
  | empty : Forest path fs [] []
  | leaf (plain : ¬Invokes r) (more : Forest path fs stack trees) :
      Forest path fs ((r,a)::stack) (.leaf r :: trees)
  | branch (ready : Ready path fs r a u kids)
      (nested : Forest path fs (under (u.name::a) kids) children) (more : Forest path fs stack trees) :
      Forest path fs ((r,a)::stack) (.branch r u children :: trees)

theorem Forest.roots (h : Forest path fs ps ts) : ts.map Tree.row = ps.map Prod.fst := by
  induction h <;> simp_all [Tree.row]

theorem Forest.empty_iff : Forest path fs [] ts ↔ ts = [] := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .empty

theorem Forest.append (a : Forest path fs left xs) (b : Forest path fs right ys) :
    Forest path fs (left++right) (xs++ys) := by
  induction a with
  | empty => exact b
  | leaf p _ ih => exact .leaf p ih
  | branch ready h _ _ ih => exact .branch ready h ih

theorem Forest.unique (h : Forest path fs ps ts) (k : Forest path fs ps us) : ts = us := by
  induction h generalizing us with
  | empty => cases k; rfl
  | leaf plain _ ih =>
    cases k with
    | leaf _ tail => rw [ih tail]
    | branch ready => exact (plain ready.1).elim
  | branch a left right ih ih' =>
    cases k with
    | leaf no => exact (no a.1).elim
    | branch b ls rs =>
      obtain ⟨rfl,rfl⟩ := a.unique b
      rw [ih ls,ih' rs]

theorem Forest.final (h : Forest path fs ps ts) : ∀ r ∈ leaves ts, ¬ Invokes r := by
  induction h with
  | empty => simp [leaves]
  | leaf plain _ ih => rw [leaves,List.forall_mem_cons]; exact ⟨plain,ih⟩
  | branch _ _ _ a b => rw [leaves,List.forall_mem_append]; exact ⟨a,b⟩

end Fragment

end ViveProofs.Parser.Family
