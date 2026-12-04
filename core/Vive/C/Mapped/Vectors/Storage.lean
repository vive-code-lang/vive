-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Growth.Results

/-! The live prefix inhabits the reserved allocation. Its complete byte
extent is representable by size_t, including after relocation. -/
namespace Vive.C.Mapped.Vectors

open Resources

structure Dense where
  storage : Storage
  values : Array UInt64
  deriving Repr, DecidableEq, Inhabited

namespace Dense
variable {b : Dense}

structure Valid (b : Dense) : Prop where
  phase : b.storage.phase = .buffer
  count : b.storage.len = b.values.size
  capacity : b.storage.len ≤ b.storage.capacity
  extent : b.storage.capacity*8 < 2^64
  backed : b.storage.capacity > 0 → b.storage.pointer.isSome

theorem Valid.bound (h : b.Valid) : b.storage.capacity < 2^64 := by have := h.extent; omega

theorem Valid.length (h : b.Valid) : b.storage.len.toUInt64.toNat = b.values.size :=
  (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.capacity h.bound)).trans h.count

theorem Valid.readable (h : b.Valid) : b.storage.readable b.values.size := by
  have ptr : b.storage.capacity = 0 ∨ b.storage.pointer.isSome := by
    by_cases z : b.storage.capacity = 0
    · exact .inl z
    · exact .inr (h.backed (by omega))
  simp only [Storage.readable,h.phase,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨h.capacity,h.bound⟩,ptr⟩,Nat.le_of_eq h.count⟩

theorem Valid.vacant : Valid ⟨Growth.vacant,#[]⟩ :=
  ⟨rfl,rfl,Nat.zero_le _,by decide,by simp [Growth.vacant]⟩

def push (b : Dense) (value : UInt64) : Dense :=
  ⟨{b.storage with len := b.storage.len+1},b.values.push value⟩

def pop (b : Dense) : Dense :=
  ⟨{b.storage with len := b.storage.len-1},b.values.pop⟩

theorem Valid.push (h : b.Valid) (space : b.storage.len < b.storage.capacity) : (b.push x).Valid :=
  ⟨h.phase,by simp [Dense.push,h.count],space,h.extent,h.backed⟩

theorem Valid.pop (h : b.Valid) : b.pop.Valid :=
  ⟨h.phase,by simp [Dense.pop,h.count],Nat.le_trans (Nat.sub_le ..) h.capacity,h.extent,h.backed⟩

theorem asks {storage : Storage} (made : (Growth.plan alloc storage n 8).published = some target)
    (larger : storage.capacity < n.toNat) :
    (Growth.plan alloc storage n 8).request.isSome := by
  apply (Growth.asks ..).mpr
  refine ⟨larger,?_⟩
  by_cases high : n.toNat*(8:UInt64).toNat < 2^64
  · exact high
  · rw [Growth.plan,if_neg (Nat.not_le.mpr larger),if_neg high] at made
    contradiction

theorem Valid.grown (h : b.Valid) (made : (Growth.plan alloc b.storage n 8).published = some s) :
    Valid {b with storage := s} := by
  rcases Growth.published made with ⟨rfl,_⟩ | ⟨ptr,_,larger,rfl⟩
  · exact h
  have extent := ((Growth.asks ..).mp (asks made larger)).2
  exact ⟨h.phase,h.count,Nat.le_trans h.capacity (Nat.le_of_lt larger),extent,by simp⟩

end Dense

end Vive.C.Mapped.Vectors
