-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Placed

namespace ViveProofs.Libraries.BTree.Repack

/-- Rebuild consumes a contiguous run of page addresses.
    Its in-order traversal can visit them in a different order. -/
structure Inventory (xs : List Nat) (start stop : Nat) : Prop where
  count : stop=start+20*xs.length
  area : ∀ i, i∈xs → start≤i ∧ i+20≤stop ∧ i%20=0
  distinct : xs.Nodup

namespace Inventory

theorem empty (i : Nat) : Inventory [] i i := ⟨rfl,by simp,by simp⟩

theorem one (on : i%20=0) : Inventory [i] i (i+20) := ⟨rfl,by simpa using on,by simp⟩

theorem permute (g : Inventory xs a b) (perm : xs.Perm ys) : Inventory ys a b :=
  ⟨by rw [←perm.length_eq];exact g.count,fun j hit => g.area _ (perm.mem_iff.mpr hit),perm.nodup_iff.mp g.distinct⟩

theorem append (left : Inventory xs a b) (right : Inventory ys b c) : Inventory (xs++ys) a c := by
  have := left.count
  have := right.count
  refine ⟨by rw [List.length_append];omega,?_,List.pairwise_append.mpr ⟨left.distinct,right.distinct,?_⟩⟩
  · intro i live
    cases List.mem_append.mp live with
    | inl mem => have := left.area i mem;omega
    | inr mem => have := right.area i mem;omega
  intro i before j after
  have := left.area i before
  have := right.area j after
  omega

end Inventory
end ViveProofs.Libraries.BTree.Repack
