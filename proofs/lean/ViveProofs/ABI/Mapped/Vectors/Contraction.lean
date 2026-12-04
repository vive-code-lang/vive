-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Vectors.Growth

/-! The temporary budget for a smaller backing includes the new
allocation until the original one is returned. A positive target
cannot overflow because it fits in the previous allocation. -/
namespace ViveProofs.ABI.Mapped.Vectors.Contraction

open Vive.Core Reference
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth (call)
open Vive.C.Mapped.Vectors (Dense provider account credit)
open Vive.C.Mapped.Owners (Ledger Allocator limit)
open Owners (Paired Agrees policyAllocator)

def returned (m : Memory) (size : Nat) := {m with held := m.held-size}

theorem credited (before : Paired l m) : Paired (credit l old) (returned m old) :=
  ⟨before.attempts,before.owners,before.released,congrArg (·-old) before.held⟩

def resize (alloc : Allocator) (l : Ledger) (s : Storage) (n : Nat) :=
  call (provider alloc l n) s (n.toUInt64*8) n.toUInt64

theorem permits {b : Dense} (before : Paired l mem) (nz : n ≠ 0) (small : n < b.storage.capacity)
    (live : b.Valid) (same : Agrees policy alloc l .reallocate n.toUInt64) :
    (resize alloc l b.storage n).published.isSome = (Reference.request policy mem n).1 := by
  have cast : n.toUInt64.toNat = n := Nat.mod_eq_of_lt (Nat.lt_trans small live.bound)
  have fits_ : ¬limit < n := by have := live.extent; unfold limit; omega
  have agree := same (cast.symm ▸ nz)
  simp only [cast,fits_,↓reduceIte,policyAllocator,before.held,before.attempts] at agree
  simp only [Reference.request,beq_iff_eq,nz,↓reduceIte,←agree,resize,call,provider]
  cases alloc l .reallocate n <;> rfl

theorem valid_resize {b : Dense} (live : b.Valid) (keep : b.storage.len ≤ n) (small : n < b.storage.capacity)
    (hit : (resize alloc l b.storage n).published = some s) :
    ({b with storage := s} : Dense).Valid ∧ s.capacity = n := by
  have cast : n.toUInt64.toNat = n := Nat.mod_eq_of_lt (Nat.lt_trans small live.bound)
  obtain ⟨id,_,eq⟩ := Option.map_eq_some'.mp hit
  subst s
  simp only [cast]
  have extent : n*8 < 2^64 := by have := live.extent; omega
  exact ⟨⟨live.phase,live.count,keep,extent,by simp⟩,True.intro⟩

theorem valid_empty {b : Dense} (live : b.Valid) (empty : b.storage.len = 0) :
    ({b with storage := b.storage.cleared} : Dense).Valid := by
  have none_ : b.values = #[] := Array.size_eq_zero_iff.mp (live.count.symm.trans empty)
  change (Dense.mk b.storage.cleared b.values).Valid
  rw [none_]
  simp only [Storage.cleared,live.phase]
  exact Dense.Valid.vacant

end ViveProofs.ABI.Mapped.Vectors.Contraction
