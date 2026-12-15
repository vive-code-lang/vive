-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Replace.Shape

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library

namespace Mutable

/-- The same residents in the same slots, with a new value exactly at
    each visited rank. This applies to either traversal order. -/
structure Changes (v u : Arena) (f : Nat → Value) (visited : Nat → Prop) : Prop where
  count : u.n = v.n
  keys : u.key = v.key
  slots : u.slot = v.slot
  put : ∀ i, visited i → u.value i = f i
  original : ∀ i, ¬visited i → u.value i = v.value i

namespace Changes

theorem init (empty : ∀ i, ¬seen i) : Changes v v f seen :=
  ⟨rfl,rfl,rfl,fun i h => (empty i h).elim,fun _ _ => rfl⟩

theorem one (live : i < v.n) (f : Nat → Value) : Changes v (Entry.Replace.tree v i live (f i)) f (i = ·) := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro t eq
    change (if i=t then f i else v.value t) = f t
    simp [eq]
  · intro t ne
    change (if i=t then f i else v.value t) = v.value t
    rw [if_neg ne]

theorem join (a : Changes v u f first) (b : Changes u w f next_)
    (bounds : ∀ i, all i ↔ first i ∨ next_ i) : Changes v w f all := by
  refine ⟨b.count.trans a.count,b.keys.trans a.keys,b.slots.trans a.slots,?_,?_⟩
  · intro i yes
    by_cases h : next_ i
    · exact b.put i h
    exact (b.original i h).trans (a.put i (((bounds i).1 yes).resolve_right h))
  · intro i no
    rw [bounds] at no
    exact (b.original i fun h => no (.inr h)).trans (a.original i fun h => no (.inl h))

end Changes

end Mutable

end ViveProofs.Libraries.BTree
