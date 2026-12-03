-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Provision

/-! A vacant pool head is reused before issuing a fresh handle.
    The high-water mark changes only for a fresh slot. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
namespace Owned
variable (x : Owned)
def handle := x.free.head?.getD x.next
def high := if x.free.isEmpty then x.next else x.arena.top
def node (v : Value) : Node := ⟨x.handle,v⟩
def remainder := x.free.tail
def spare := initialFree x.remainder
theorem high_count : x.high.toNat=x.items.length+1+x.remainder.length := by
  have h := x.managed.count
  cases eq : x.free <;> simp [high,eq,fresh,remainder] at * <;> omega
theorem upper : x.arena.top.toNat≤x.high.toNat := by unfold high; split <;> simp [fresh]
theorem latest : x.handle.toNat≤x.high.toNat := by
  have q := x.managed.ceiling
  cases h : x.free
  · simp [handle,high,h]
  · rename_i a b; simp [handle,high,h]; exact q a (by simp [h])
theorem capacity (h : x.enough) : x.high.toNat≤x.arena.cap := by
  have p := x.managed.within
  cases e : x.free <;> simp [e,enough,high,fresh] at * <;> omega
theorem order (h : x.enough) : x.items.length+1≤limit := by
  have a := x.high_count
  have b := x.capacity h
  have c := x.managed.capacity
  omega
theorem pool : x.arena.pool x.remainder := by
  have h := x.managed.slots
  cases e : x.free <;> simp_all [Arena.pool,remainder]
theorem unique : x.remainder.Nodup := by
  have h := x.managed.unique
  cases e : x.free <;> simp_all [remainder]
theorem new_ : x.handle∉x.remainder := by
  have h := x.managed.unique
  cases e : x.free <;> simp_all [remainder,handle]
theorem vacant (h : x.enough) : x.arena.Vacant x.handle := by
  cases e : x.free
  · simp only [handle,e,List.head?_nil,Option.getD_none]
    have cap : x.arena.top.toNat<x.arena.cap := by simpa [enough,e] using h
    have lim := x.managed.capacity
    have v := x.fresh
    refine ⟨⟨fun z => by simp [z] at v,by omega⟩,?_⟩
    unfold Arena.spare slot; rw [v,Nat.add_sub_cancel]
    exact x.managed.unused _ (Nat.le_refl _) cap
  · rename_i v vs
    have p := x.managed.slots
    rw [e] at p
    simpa [handle,e] using p.1
theorem fits (h : x.enough) : x.arena.Fits x.handle :=
  Arena.addressable _ x.managed.extents (x.vacant h).valid (Arena.vacancy (x.vacant h))
theorem ceiling : below x.high.toNat (ids x.items++x.remainder) := by
  intro k h
  apply Nat.le_trans _ (upper x)
  apply x.managed.ceiling
  cases List.mem_append.mp h with
  | inl y => simp [y]
  | inr y => exact List.mem_append.mpr (.inr (List.mem_of_mem_tail y))
end Owned
end Linked

end Vive.Core.Reference.Library.Collection
