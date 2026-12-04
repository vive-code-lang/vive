-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Accounting

/-! The physical allocation asks for whole words in bytes. Its publication
is equivalent to the Reference reservation decision, under agreement of
the hooks and of any size refusal before a hook. -/
namespace ViveProofs.ABI.Mapped.Vectors

open Vive.Core (RunPolicy)
open Vive.Core.Reference
open Vive.C.Resources (Storage)
open Vive.C.Resources.Growth
open Vive.C.Mapped.Vectors (Dense provider account)
open Vive.C.Mapped.Owners (Ledger Allocator limit)
open Owners (Paired Agrees policyAllocator)

theorem created (got : (plan alloc vacant n w).published = some dst) :
    (Dense.mk dst #[]).Valid ∧ dst.capacity = n.toNat := by
  rcases published got with ⟨rfl,z⟩ | ⟨ptr,_,_,rfl⟩
  · exact ⟨by unfold Dense.Valid; decide,(Nat.eq_zero_of_le_zero z).symm⟩
  · simp [Dense.Valid,vacant,Storage.readable]; exact UInt64.toNat_lt n

theorem fits (n : UInt64) : n.toNat*8 < 2^64 ↔ n.toNat ≤ limit := by unfold limit; omega

theorem status (before : Paired l mem) (same : Agrees policy alloc l .reallocate n) :
    (plan (provider alloc l n.toNat) vacant n 8).published.isSome =
      (Vive.Core.Reference.request policy mem n.toNat).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [outcome]
  change (_ ∨ n.toNat*8 < 2^64 ∧ _) ↔ _
  rw [fits]
  by_cases zero : n.toNat = 0
  · simp [zero,Vive.Core.Reference.request]
  have agreed := same zero
  simp only [policyAllocator,before.held,before.attempts] at agreed
  by_cases over : limit < n.toNat
  · simp only [if_pos over] at agreed
    simp [Vive.Core.Reference.request,zero,← agreed,Nat.not_le.mpr over]
  · simp only [if_neg over] at agreed
    simp [Vive.Core.Reference.request,zero,← agreed,Nat.le_of_not_gt over,provider]

theorem records (before : Paired l mem)
    (allowed : a.published.isSome = (Vive.Core.Reference.request policy mem n).1) :
    Paired (account l n a) (Vive.Core.Reference.request policy mem n).2 := by
  by_cases z : n = 0
  · subst n
    simp only [account,Vive.Core.Reference.request,beq_self_eq_true,↓reduceIte,Nat.add_zero]
    exact ⟨before.attempts,before.owners,before.released,by simp [before.held]⟩
  simp only [Vive.Core.Reference.request,beq_iff_eq,z,↓reduceIte] at allowed ⊢
  refine ⟨?_,before.owners,before.released,?_⟩
  · simp [account,before.attempts,z]
  · simp only [account,allowed,before.held]

theorem regions (policy : RunPolicy) (mem : Memory) (n : Nat) :
    (Vive.Core.Reference.request policy mem n).2.regions = mem.regions := by
  unfold Vive.Core.Reference.request
  split <;> rfl

end ViveProofs.ABI.Mapped.Vectors
