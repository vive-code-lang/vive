-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Available

namespace ViveProofs.Libraries.BTree.Insert.Leaf

open Vive.Core Reference
variable {v : Arena}

def pick (v : Arena) := if v.free.toNat=0 then v.top.toNat else v.free.toNat-1
def top (v : Arena) := if v.free.toNat=0 then v.top.toNat+1 else v.top.toNat
def free (v : Arena) := if v.free.toNat=0 then 0 else v.links.map (pick v)

structure Space (v : Arena) : Prop where
  room : v.n<v.cells.size
  inside : pick v < v.cells.size
  vacant : v.cells[pick v]? = some none

theorem Space.distinct (g : Space v) (low : i<v.n) : pick v ≠ v.slot i := by
  intro eq
  have := g.vacant
  rw [eq,v.resident i low] at this
  cases this

structure Supply (v : Arena) (holes : List Nat) : Prop extends Space v where
  limit : top v ≤ v.cells.size
  used : pick v < top v
  old : v.top.toNat ≤ top v
  count : top v=v.n+1+holes.tail.length
  head_ : free v=head holes.tail
  chain : Chain v.links holes.tail
  fresh : pick v ∉ holes.tail

private theorem vacant (h : i<v.cells.size) (z : v.cells[i]?.join=none) : v.cells[i]?=some none := by
  rw [Array.getElem?_eq_getElem h] at z ⊢
  exact congrArg some z

theorem supply (s : SlotsReady v holes) (room : v.n<v.cells.size) : Supply v holes := by
  cases holes with
  | nil =>
    have nil_ : v.free.toNat=0 := s.free
    have empty : v.top.toNat=v.n := s.count
    have absent : v.cells[v.top.toNat]?.join=none := by
      cases eq : v.cells[v.top.toNat]?.join with
      | none => rfl
      | some val =>
        obtain ⟨i,low,hit⟩ := v.complete v.top.toNat (by rw [eq];rfl)
        have := s.used i low
        omega
    have taken : Space v :=
      ⟨room,by simp [pick,nil_,empty,room],by rw [pick,if_pos nil_];exact vacant (by omega) absent⟩
    refine ⟨taken,?_,?_,?_,?_,?_,.nil,by simp⟩ <;> simp [top,pick,free,head,nil_,empty] <;> omega
  | cons i rest =>
    have first : v.free.toNat=i+1 := s.free
    have nonzero : v.free.toNat≠0 := by omega
    have slot : pick v=i := by rw [pick,if_neg nonzero,first];omega
    have end_ : top v=v.top.toNat := if_neg nonzero
    have area := s.capacity
    obtain ⟨low,vac⟩ := s.empty i (by simp)
    have taken : Space v := ⟨room,by omega,by rw [slot];exact vacant (by omega) vac⟩
    have count := s.count
    rw [List.length_cons] at count
    cases s.chain with
    | cons link tail =>
      refine ⟨taken,by omega,by omega,by omega,by simp only [List.tail_cons];omega,?_,tail,?_⟩
      · rw [free,if_neg nonzero,slot];exact link
      rw [slot];exact (List.nodup_cons.mp s.unique).1

end ViveProofs.Libraries.BTree.Insert.Leaf
