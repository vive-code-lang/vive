-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Admission
import ViveProofs.Libraries.BTree.Entry.RankKey

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference IndexedSort
variable {v u : Arena}

def less (v : Store) (a b : Value) := v.order.le a b ∧ ¬v.order.le b a

structure Cut (v : Store) (key : Value) (pos : Nat) : Prop where
  ready : v.projection.Ready key
  bound : pos ≤ v.n
  before : ∀ i, i<pos → less v (v.key i) key
  after : ∀ i, pos ≤ i → i<v.n → less v key (v.key i)

theorem Bindings.cut {key : Value} (same : Bindings a b) (g : Cut a key pos) : Cut b key pos := by
  refine ⟨same.projection ▸ g.ready,same.count ▸ g.bound,?_,?_⟩
  · simpa only [less,Store.order,same.projection,same.key] using g.before
  simpa only [less,Store.order,same.projection,same.key,same.count] using g.after

/-- The selected comparator rules out incomparable keys. On
    absence the cut separates the store strictly on both sides. -/
theorem cut (g : Entry.RankKey.Layout p q v.projection) (x : Entry.Needle v) (miss : x.rank=none)
    (pol : RunPolicy) (m : Memory) : Cut v.toStore x.needle x.place := by
  have trichotomy (i : Nat) (hi : i<v.n) :
      (i<x.place ∧ less v.toStore (v.key i) x.needle) ∨ (x.place≤i ∧ less v.toStore x.needle (v.key i)) := by
    obtain ⟨_,r,_,tag⟩ := Entry.RankKey.worker (pol:=pol) (m:=m) g x.ready hi
    rcases tag.values with rfl|rfl|rfl
    · exact .inl ⟨x.cut.lt hi tag,tag.left.mp (by decide),fun yes => tag.right.mpr yes rfl⟩
    · have yes := x.toLookup.hit hi tag
      rw [miss] at yes
      cases yes
    exact .inr ⟨x.cut.gt hi tag,tag.right.mp (by decide),fun yes => tag.left.mpr yes rfl⟩
  refine ⟨x.ready,x.cut.1,?_,?_⟩
  · intro i lo
    rcases trichotomy i (Nat.lt_of_lt_of_le lo x.cut.1) with a | b
    · exact a.2
    omega
  intro i lo hi
  rcases trichotomy i hi with a | b
  · omega
  exact b.2

end ViveProofs.Libraries.BTree.Insert
