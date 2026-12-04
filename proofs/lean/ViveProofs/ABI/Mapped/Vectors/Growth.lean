-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Allocation
import ViveProofs.ABI.Mapped.Vectors.Frame

/-! Live capacity counts against the allocation credit of the active frame.
Growth charges only the added elements. Reallocation requests carry
the complete new byte count and the previous pointer. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core Reference
open Reference.Ownership (Asset)
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth (Answer plan published call)
open Vive.C.Mapped.Vectors (Dense provider account)
open Vive.C.Mapped.Owners (Ledger Allocator limit)
open Owners (Paired Extends policyAllocator)

theorem Received.funds (got : Received cells slots d b) (idx : d < slots.size)
    (paid : Asset.capacity.frame slots ≤ held) : b.storage.capacity ≤ held := by
  have one := Asset.capacity.bounded idx
  have value := FrameOccupancy.Composition.source_slot got.live
  rw [value,Asset.some,show logical b = Value.buffer b.storage.capacity (b.values.map Value.word) from rfl,Asset.buffer] at one
  simp only [Asset.quota,↓reduceIte] at one
  omega

def grow (alloc : Allocator) (l : Ledger) (s : Storage) (n : UInt64) :=
  plan (provider alloc l (n.toNat-s.capacity)) s n 8

theorem growth (before : Paired l mem) (funds : s.capacity ≤ l.held)
    (same : Extends policy alloc l s.capacity n) :
    (grow alloc l s n).published.isSome = (Reference.request policy mem (n.toNat-s.capacity)).1 := by
  unfold grow plan
  by_cases held : n.toNat ≤ s.capacity
  · simp [Reference.request,held,Nat.sub_eq_zero_of_le held]
  have nz : n.toNat-s.capacity ≠ 0 := by omega
  have agreed := same funds (by omega)
  simp only [policyAllocator,before.held,before.attempts] at agreed
  have width : (8 : UInt64).toNat = 8 := rfl
  simp only [Reference.request,beq_iff_eq,nz,held,↓reduceIte,width,fits,←agreed]
  by_cases over : limit < n.toNat
  · simp [over,Nat.not_le.mpr over]
  · simp [over,Nat.le_of_not_gt over,call,provider]
    cases alloc l .reallocate (n.toNat-s.capacity) <;> rfl

theorem received {b : Dense} (valid : b.Valid) (more : b.storage.capacity < n.toNat)
    (made : (grow alloc l b.storage n).published = some nextStorage) :
    ({b with storage := nextStorage} : Dense).Valid ∧ nextStorage.capacity = n.toNat ∧
      (grow alloc l b.storage n).request.isSome := by
  refine ⟨valid.grown made,?_,Dense.asks made more⟩
  rcases published made with ⟨_,old⟩ | ⟨ptr,_,_,rfl⟩
  · omega
  · rfl

theorem keep (live : (d,t) ∈ row) : Native.MappedC.Bodies.emit row d t ⊆ row := by
  intro h hit
  rcases List.mem_cons.mp hit with rfl | hit
  · exact live
  · exact (List.mem_filter.mp hit).1

end ViveProofs.ABI.Mapped.Vectors
