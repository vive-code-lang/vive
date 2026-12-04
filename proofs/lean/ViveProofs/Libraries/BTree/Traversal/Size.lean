-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Traversal.Stack

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Traversal

open Resident.Stable (Indices)

/-- Each level uses two words per stack. A consumed map stores two
    disjoint stacks in its original links allocation. -/
def depthWords (lo hi height : Nat) := if lo < hi then height*2 else 0

abbrev Shape (v : Arena) (height : Nat) :=
  (v.root = 0 ∧ v.nodes.size = 0 ∧ v.n = 0 ∧ height = 0) ∨ Tree v v.root 0 v.n height

theorem shape (v : Arena) (valid : Valid v) : ∃ height, Shape v height := by
  rcases valid with zero | ⟨z,t⟩
  · exact ⟨0,.inl ⟨zero.1,zero.2.1,zero.2.2,rfl⟩⟩
  · exact ⟨_,.inr t⟩

theorem height_pos (t : Tree v a l h z) : 0 < z := by cases t <;> omega

theorem four_per_level (t : Tree v a l h z) :
    (z ≠ 1 ∨ 4 ≤ v.cell a) → l+4*z ≤ h := by
  induction t with
  | leaf node _ _ =>
    rintro (bad|ok)
    · exact (bad rfl).elim
    · rw [node.header] at ok
      have start := node.inside 0 (by omega)
      have last := node.inside 3 (by omega)
      have := node.ordered 0 1 (by decide) (by omega)
      have := node.ordered 1 2 (by decide) (by omega)
      have := node.ordered 2 3 (by decide) (by omega)
      omega
  | branch node live filled kids ih =>
    intro _
    have first := Nat.zero_le node.count
    have second : 1 ≤ node.count := live
    have pos := height_pos (kids 0 first)
    have a := ih 0 first (.inr (filled 0 first))
    have b := ih 1 second (.inr (filled 1 second))
    have c := (node.between second).2.2
    simp only [Node.left,Node.right,if_pos live,ite_true] at a
    simp [Node.left] at b
    omega

abbrev needed (v : Arena) (z : Nat) := depthWords 0 v.n z

theorem reserve (v : Arena) (h : Shape v z) : 2*needed v z ≤ max 4 v.n := by
  unfold needed depthWords
  split
  · rcases h with zero | shape
    · have := zero.2.2.1; omega
    by_cases leaf : z = 1
    · omega
    have := four_per_level shape (.inl leaf)
    omega
  · omega

theorem fits (v : Arena) (h : Shape v z) : needed v z < UInt64.size := by
  have := reserve v h
  have := v.toStore.fit
  have four : 4 < UInt64.size := by decide
  omega

end Traversal

end ViveProofs.Libraries.BTree
