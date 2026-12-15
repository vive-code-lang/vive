-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Grow.Stock

namespace ViveProofs.Libraries.BTree.Insert.Grow

open Vive.Core Reference
open Resident.Stable (Indices)
variable {v : Arena} {holes : List Nat}

private theorem chain {w : Indices} (g : Chain w holes) : Chain (words w n) holes := by
  induction g with
  | nil => exact .nil
  | cons link _ tail => exact .cons ((same _ _ _).trans link) tail

theorem nodeSlots (g : SlotsReady v holes) (ok : possible v) : SlotsReady (nodes v ok) holes :=
  ⟨g.links,g.capacity,g.count,g.used,g.unique,g.empty,g.free,g.chain⟩

theorem linkSlots (g : SlotsReady v holes) (ok : possible v) : SlotsReady (links v ok) holes := by
  have room : v.cells.size ≤ (words v.links (target v)).size := by rw [count];have := g.links;omega
  exact ⟨room,g.capacity,g.count,g.used,g.unique,g.empty,g.free,chain g.chain⟩

theorem entrySlots (g : SlotsReady v holes) (ok : possible v) : SlotsReady (entries v ok) holes := by
  have room : target v ≤ (words v.links (target v)).size := by rw [count];omega
  have high : v.top.toNat ≤ target v := Nat.le_trans g.capacity (Nat.le_of_lt (larger v))
  refine ⟨by rw [capacity];exact room,by rw [capacity];exact high,g.count,g.used,g.unique,?_,g.free,chain g.chain⟩
  intro i hit
  exact ⟨(g.empty i hit).1,(sameCell _ _ _).trans (g.empty i hit).2⟩

theorem nodeBlank (b : Blank v) (ok : possible v) : Blank (nodes v ok) :=
  ⟨b.root,b.capacity,b.top,b.free,(same _ _ _).trans b.count,(same _ _ _).trans b.marker⟩

theorem linkBlank (b : Blank v) (ok : possible v) : Blank (links v ok) :=
  ⟨b.root,b.capacity,b.top,b.free,(same _ _ _).trans b.count,(same _ _ _).trans b.marker⟩

theorem Receipt.denial (refused : Receipt v pol m false out after) (ok : Available v) :
    out.toStore=v.toStore ∧ Available out := by
  obtain ⟨holes,ready⟩ := ok.slots
  cases refused with
  | overflow _ | noNodes _ _ => exact ⟨rfl,ok⟩
  | noLinks cap _ _ =>
    refine ⟨rfl,⟨holes,nodeSlots ready cap⟩,?_⟩
    cases ok.index with
    | inl no => exact .inl (nodeBlank no cap)
    | inr old => obtain ⟨t,h,s,init⟩ := old;exact .inr ⟨t,h,s,nodeStock init cap⟩
  | noEntries cap _ _ _ =>
    refine ⟨rfl,⟨holes,linkSlots ready cap⟩,?_⟩
    cases ok.index with
    | inl no => exact .inl (linkBlank no cap)
    | inr old => obtain ⟨t,h,s,init⟩ := old;exact .inr ⟨t,h,s,linkStock init cap⟩

end ViveProofs.Libraries.BTree.Insert.Grow
