-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Drained

namespace ViveProofs.Libraries.BTree.Divide

open Vive.Core Reference
open Resident.Stable (Indices)
variable {v : Arena} {cells : Array (Option Value)}

private theorem copy (chain : Insert.Chain w xs) (same : ∀ j, j∈xs → l.map j=w.map j) : Insert.Chain l xs := by
  induction chain with
  | nil => exact .nil
  | cons head _ tail => exact .cons ((same _ List.mem_cons_self).trans head) (tail (fun _ h => same _ (.tail _ h)))

/-- After i slot addresses have been recycled, the remaining
    addresses still lie outside the free list. -/
structure Holes (x : Slice v) (cells : Array (Option Value)) (i : Nat) (links : Indices) (xs : List Nat) : Prop where
  same : v.links.Same links
  count : v.top.toNat+i=v.n+xs.length
  unique : xs.Nodup
  empty : ∀ j, j∈xs → j<v.top.toNat ∧ cells[j]?.join=none
  pending : ∀ k, i≤k → k<x.n → x.slot k∉xs
  chain : Insert.Chain links xs

namespace Holes

theorem start {x : Entry.Needle v} (ready : Insert.SlotsReady v xs) (drained : (moving x).Drained 0 cells)
    (links : Linked x w) : Holes (moving x) cells 0 w xs := by
  have off (j) (h : j∈xs) := (ready.empty j h).2
  have keep (j) (h : j∈xs) := drained.outside j (fun _ lo => (moving x).away lo (off j h))
  exact ⟨links.toSame,ready.count,ready.unique,fun j h => ⟨(ready.empty j h).1,by rw [keep j h];exact off j h⟩,
    fun k _ live h => (moving x).away live (off _ h) rfl,copy ready.chain (fun j h => links.empty _ (off j h))⟩

variable {x : Slice v}

theorem fit (s : Holes x cells i l xs) : Insert.head xs<UInt64.size := by
  cases xs with
  | nil => exact (by decide : 0<UInt64.size)
  | cons j js =>
    have := (s.empty j List.mem_cons_self).1
    have : v.top.toNat<UInt64.size := UInt64.toNat_lt _
    change j+1<UInt64.size
    omega

theorem push (s : Holes x cells i l xs) (ready : Insert.SlotsReady v old)
    (gone : x.Drained 0 cells) (low : i<x.n) :
    Holes x cells (i+1) (l.write (x.slot i) (Insert.head xs)) (x.slot i::xs) := by
  have room : x.slot i<l.size := by rw [s.same.size];exact Nat.lt_of_lt_of_le (x.inside low) ready.links
  have off := s.pending _ (Nat.le_refl _) low
  have n := s.count
  refine ⟨s.same.trans ⟨rfl,Indices.size_write⟩,by rw [List.length_cons];omega,List.nodup_cons.mpr ⟨off,s.unique⟩,
    ?_,?_,.cons (l.at_write room s.fit) (s.chain.write off)⟩
  · intro j h
    rcases List.mem_cons.mp h with rfl|old
    · exact ⟨ready.used _ (x.live low),gone.empty low⟩
    exact s.empty _ old
  intro k after here hit
  rcases List.mem_cons.mp hit with eq|old
  · have := x.unique here low eq;omega
  exact s.pending _ (by omega) here old

end Holes
end ViveProofs.Libraries.BTree.Divide
