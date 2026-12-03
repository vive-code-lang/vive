-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Directory
import Vive.Core.Reference.Library.Collection.Linked.Reserve
import Vive.Core.Reference.Library.Collection.Laws.Construction.Directory

/-! Initialization and every reservation outcome give a managed
    arena. A reservation can prepare an unused handle while
    keeping the live sequence and free chain intact. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Arena
def empty (id n : Nat) : Arena := ⟨Array.replicate n none,id,Array.replicate (2*n) 0,0,0,0,0⟩
theorem initial (id n : Nat) (fit : n≤limit) : (empty id n).Managed [] [] := by
  have active : (empty id n).Represents [] := by
    refine ⟨rfl,rfl,by simp,True.intro,?_,by simp⟩
    simp [count,empty,Store.count]
  refine ⟨active,rfl,True.intro,by simp,rfl,by simp [below,ids],by simpa [cap,empty],by simp [cap,empty],?_,?_⟩
  · simp [cap,empty,Nat.mul_comm]
  · intro i _ h; simp [empty,cap] at h; simp [empty,h]
variable {a : Arena}
theorem reserve_pool (p : a.pool ks) (w n) : (a.grow w n).pool ks := by
  induction ks with
  | nil => exact True.intro
  | cons h hs ih =>
    have pos := vacancy p.1
    exact ⟨⟨p.1.valid,(IndexedBuffer.extend_old _ _ pos).trans p.1.empty⟩,grow_near a w n p.2.1,ih p.2.2⟩
theorem reserve_unused (h : a.unused) (w n) : (a.grow w n).unused := by
  intro i lo hi
  rw [grow_cap] at hi
  change (IndexedBuffer.extend a.rows n none)[i]?=some none
  by_cases old : i<a.cap
  · exact (IndexedBuffer.extend_old _ _ old).trans (h i lo old)
  · exact IndexedBuffer.extend_new _ _ (Nat.le_of_not_gt old) (by omega)
theorem Managed.grow (h : a.Managed xs ks) (fit : n≤limit) (space : n*2≤w) : (a.grow w n).Managed xs ks := by
  have cap := h.capacity
  have extent := h.extents
  have bound := h.within
  refine ⟨h.active.grow _ _,h.head,reserve_pool h.slots _ _,h.unique,h.count,h.ceiling,?_,?_,?_,reserve_unused h.unused _ _⟩
  · rw [grow_cap]; omega
  · change a.top.toNat ≤ (a.grow w n).cap; rw [grow_cap]; omega
  · rw [grow_cap]; simp only [Arena.grow,amount]; omega
end Arena
namespace Reserve
theorem managed (r : Request) (ok : r.arena.Managed xs ks) : (after r).state.arena.Managed xs ks := by
  simp only [after]
  split
  · exact ok
  split
  · rename_i h
    have v := target_bound r h
    simp only [pay]
    split
    · split
      · exact ok.grow v (Nat.le_refl _)
      · exact ok.grow (Nat.zero_le _) (Nat.zero_le _)
    · exact ok
  · exact ok
theorem top (r : Request) : (after r).state.arena.top=r.arena.top := by
  simp only [after,keep,pay]; repeat' split
  all_goals rfl
end Reserve
namespace Owned
def request (r : Owned) (n : UInt64) := Reserve.Request.mk r.toState n (by
  have h := r.managed.capacity; unfold limit at h; omega)
def grow (r : Owned) (n : UInt64) : Owned :=
  ⟨(Reserve.after (r.request n)).state,r.items,r.free,Reserve.managed _ r.managed⟩
def next (r : Owned) := r.arena.top+1
theorem fresh (r : Owned) : r.next.toNat = r.arena.top.toNat+1 := by
  have h := r.managed.within
  have b := r.managed.capacity
  unfold limit at b
  rw [next,UInt64.toNat_add]
  change (r.arena.top.toNat+1)%2^64=r.arena.top.toNat+1
  exact Nat.mod_eq_of_lt (by omega)
def enough (r : Owned) := r.free≠[] ∨ r.arena.top.toNat<r.arena.cap
def required (r : Owned) := if r.free.isEmpty then r.next else 0
def prepared (r : Owned) := r.grow r.required
def available (r : Owned) := (Reserve.after (r.request r.required)).ok
theorem access (r : Owned) (h : r.available) : r.prepared.enough := by
  have size := Reserve.ensures _ h
  change r.required.toNat ≤ r.prepared.arena.cap at size
  have top : r.prepared.arena.top=r.arena.top := Reserve.top _
  by_cases free : r.free=[]
  · right; simp [required,free,fresh] at size; rw [top]; omega
  · exact Or.inl free
theorem supplies (r : Owned) (h : r.enough) : r.prepared=r ∧ r.available := by
  have need : r.required.toNat≤r.arena.cap := by
    cases z : r.free
    · simp [required,z,fresh]; unfold enough at h; simp only [z,ne_eq,not_true_eq_false,false_or] at h; omega
    · simp [required,z]
  have got : Reserve.after (r.request r.required)=Reserve.keep (r.request r.required) true := by
    change (if r.required.toNat≤r.arena.cap then _ else _) = _
    rw [if_pos need]
  simp only [prepared,available,grow,got,Reserve.keep]; exact ⟨rfl,True.intro⟩
end Owned
end Linked

end Vive.Core.Reference.Library.Collection
