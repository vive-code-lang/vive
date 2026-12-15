-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Retain.Survivors

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Retain

def previous (v : Arena) (f : Choice) (k j : Nat) :=
  if j = 0 then 0 else v.slot (rank f k (j-1))+1

private theorem samePrev (v : Arena) (f : Choice) (old : j ≤ kept f k) :
    previous v f (k+1) j = previous v f k j := by
  by_cases first : j=0
  · simp [previous,first]
  simp [previous,first,rank,show j-1 < kept f k by omega]

structure Chain (v : Arena) (f : Choice) (k : Nat) (u : State) : Prop where
  head : u.head.toNat = previous v f k (kept f k)
  link : ∀ j, j < kept f k → u.links.map (v.slot (rank f k j)) = previous v f k j

namespace Chain

private theorem step (h : Chain v f k u) (live : k < v.n) (room : v.slot k < u.links.size) :
    Chain v f (k+1) (u.decide v k (f k)) := by
  have old (j : Nat) (low : j < kept f k) (value : Nat) :
      (u.links.write (v.slot k) value).map (v.slot (rank f (k+1) j)) = previous v f (k+1) j := by
    have inside := ((Selection.exact_ f k).live j low).1
    have diff : v.slot k ≠ v.slot (rank f k j) := by
      intro yes
      have := v.unique k _ live (Nat.lt_trans inside live) yes
      omega
    rw [rank,if_pos low,u.links.kept diff,h.link j low,samePrev v f (Nat.le_of_lt low)]
  cases pick : f k with
  | none =>
    have count : kept f (k+1) = kept f k := by simp [kept,pick]
    refine ⟨?_,fun j lt => old j (count ▸ lt) _⟩
    rw [count,samePrev v f (Nat.le_refl _)]
    exact h.head
  | some x =>
    have count : kept f (k+1) = kept f k+1 := by simp [kept,pick]
    have here : rank f (k+1) (kept f k) = k := by simp [rank]
    have fit : v.slot k+1 < UInt64.size := by have := v.width; have := v.inside live; omega
    refine ⟨?_,?_⟩
    · change (v.slot k+1).toUInt64.toNat = _
      rw [UInt64.toNat_ofNat_of_lt' fit]
      simp [count,previous,here]
    intro j lt
    by_cases early : j < kept f k
    · exact old j early _
    have : j = kept f k := by omega
    subst j
    rw [here,samePrev v f (Nat.le_refl _)]
    exact (u.links.at_write room (UInt64.toNat_lt u.head)).trans h.head

theorem scanned (v : Arena) (f : Choice) (space : v.cells.size ≤ v.links.size) (ok : k ≤ v.n) :
    Chain v f k (scan v f k) := by
  induction k with
  | zero => exact ⟨rfl,by simp [kept]⟩
  | succ k ih =>
    have live : k < v.n := ok
    have room := (Prefix.scanned v f (Nat.le_of_lt live)).room space live
    exact (ih (Nat.le_of_lt live)).step live room

end Chain

end Retain

end ViveProofs.Libraries.BTree
