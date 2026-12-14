-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Adapter.Structure

/-! The initial backing is zero or the smallest power of two through
    2^63 covering the requested capacity. A larger request refuses
    before consulting the allocator. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Init
open Adapter

def seek (n i : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 => if n ≤ 2^i then some (2^i) else seek n (i+1) k

def choice (n : Nat) := if n = 0 then some 0 else seek n 0 64

def legal (w : Nat) := w = 0 ∨ ∃ j ≤ 63, 2^j = w
theorem ceiling (h : legal w) : w ≤ 2^63 := by
  rcases h with rfl | ⟨_,lt,rfl⟩
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_of_le (by decide) lt

private theorem sufficient (h : seek n i k = some w) (bound : i+k ≤ 64) : legal w ∧ n ≤ w := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [seek] at h
    split at h
    · cases h
      exact ⟨.inr ⟨i,by omega,rfl⟩,by assumption⟩
    · exact ih h (by omega)

private theorem minimal (le : i ≤ j) (lt : j < i+k) (capacity : n ≤ 2^j) :
    ∃ w, seek n i k = some w ∧ w ≤ 2^j := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [seek]
    split
    · exact ⟨_,rfl,Nat.pow_le_pow_of_le (by decide) le⟩
    · have ne : i ≠ j := by intro eq; subst i; contradiction
      exact ih (by omega) (by omega)

theorem enough (h : choice n = some w) : legal w ∧ n ≤ w := by
  unfold choice at h
  split at h
  · cases h; exact ⟨.inl rfl,by omega⟩
  · exact sufficient h (by decide)

theorem least (ok : legal w) (le : n ≤ w) : ∃ u, choice n = some u ∧ u ≤ w := by
  unfold choice
  split
  · exact ⟨_,rfl,Nat.zero_le _⟩
  · rcases ok with rfl | ⟨j,lt,rfl⟩
    · omega
    · exact minimal (Nat.zero_le _) (by omega) le

theorem overflow (n : Nat) : choice n = none ↔ 2^63 < n := by
  constructor
  · intro e
    by_cases le : n ≤ 2^63
    · obtain ⟨_,eq,_⟩ := least (.inr ⟨63,Nat.le_refl _,rfl⟩) le
      rw [e] at eq; contradiction
    · omega
  · intro gt
    cases h : choice n
    · rfl
    · obtain ⟨valid,nle⟩ := enough h
      have := ceiling valid
      omega

structure Request where
  capacity : UInt64
  policy : RunPolicy
  mem : Memory
def Request.alloc (r : Request) (w : Nat) := Reference.request r.policy r.mem w
def Request.make (r : Request) : Option Nat → Option Ring × Memory
  | none => (none,r.mem)
  | some w => (if (r.alloc w).1 then some (Ring.empty w) else none,(r.alloc w).2)
def Request.width (r : Request) := choice r.capacity.toNat
def Request.result (r : Request) := (r.make r.width).1
def Request.final (r : Request) := (r.make r.width).2

theorem Request.zero (r : Request) (z : r.capacity = 0) : r.result = some (Ring.empty 0) ∧ r.final = r.mem := by
  unfold result final width; rw [z]; exact ⟨rfl,rfl⟩

theorem Request.oversize (r : Request) (large : 2^63 < r.capacity.toNat) : r.result = none ∧ r.final = r.mem := by
  unfold result final width; rw [(overflow _).mpr large]; exact ⟨rfl,rfl⟩

theorem Request.success {r : Request} (h : r.result = some v) :
    v = Ring.empty v.cap ∧ v.Valid ∧ r.capacity.toNat ≤ v.cap ∧ legal v.cap ∧
      ∀ cap, legal cap → r.capacity.toNat ≤ cap → v.cap ≤ cap := by
  unfold result at h
  cases e : r.width with
  | none => rw [e] at h; contradiction
  | some w =>
    rw [e,make] at h; dsimp only at h
    split at h
    · cases h
      obtain ⟨ok,le⟩ := enough e
      refine ⟨rfl,Ring.Valid.empty (ceiling ok),le,ok,?_⟩
      intro cap avail above
      obtain ⟨u,hu,min⟩ := least avail above
      have eq := Option.some.inj (e.symm.trans hu)
      exact eq.symm ▸ min
    · contradiction

def fields (capacityFirst : Bool) (deq cap : α) :=
  if capacityFirst then #[cap,deq] else #[deq,cap]

def Request.spec (capacityFirst : Bool) (r : Request) : Call :=
  let count := word r.capacity
  ⟨fields capacityFirst none count,r.mem,r.policy,0,r.result.isSome,
   fields capacityFirst (r.result.map Ring.owner) count,r.final⟩

end Init

end Vive.Core.Reference.Library.WordDeque
