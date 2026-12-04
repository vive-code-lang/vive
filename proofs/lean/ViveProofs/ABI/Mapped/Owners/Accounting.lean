-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Owners.Contents

/-! Match only reached allocation decisions to the Reference policy.
Allocation identifiers are issuance ordinals. Both ledgers record
the same attempted count, created count, release order and live words. -/
namespace ViveProofs.ABI.Mapped.Owners

open Vive.Core Native.MappedC.Bodies Native.MappedC.Owners
open Reference Reference.Machine
open Vive.C.Mapped
open Vive.C.Mapped.Body (Cells Space Point Block)
open Vive.C.Mapped.Owners (Flavor Hook Buffer Data Ledger Allocator)
open ABI.Mapped.Bodies (Holds Rep)

structure Paired (l : Ledger) (m : Memory) : Prop where
  attempts : l.attempts = m.attempts
  owners : l.created = m.owners
  released : l.released = m.released
  held : l.held = m.held

def policyAllocator (policy : RunPolicy) : Allocator := fun l _ n =>
  l.held + n ≤ policy.maxElements && policy.denyAttempt != some l.attempts

def Agrees (policy : RunPolicy) (alloc : Allocator) (l : Ledger) (mode : Hook) (n : UInt64) :=
  n.toNat ≠ 0 → (if Vive.C.Mapped.Owners.limit < n.toNat then false else alloc l mode n.toNat) =
    policyAllocator policy l mode n.toNat

/-- Growing a funded allocation touches its entire byte extent but
only the additional elements count against the source policy. -/
def Extends (policy : RunPolicy) (alloc : Allocator) (l : Ledger) (old : Nat) (n : UInt64) :=
  old ≤ l.held → old < n.toNat →
    (if Vive.C.Mapped.Owners.limit < n.toNat then false else alloc l .reallocate (n.toNat-old)) =
      policyAllocator policy l .reallocate (n.toNat-old)

def Realizable (p : RunPolicy) := p.maxElements ≤ Vive.C.Mapped.Owners.limit

theorem ordinary : Realizable {} := by unfold Realizable; decide

theorem policy_extends (fits : Realizable policy) : Extends policy (policyAllocator policy) l old n := by
  intro held grows
  unfold Realizable at fits
  split
  · rename_i high
    have denied : ¬l.held + (n.toNat-old) ≤ policy.maxElements := by omega
    simp [policyAllocator,denied]
  · rfl

theorem policy_agrees (fits : Realizable policy) : Agrees policy (policyAllocator policy) l kind n := by
  intro _
  split
  · have bad : ¬l.held + n.toNat ≤ policy.maxElements := by unfold Realizable at fits; omega
    simp [policyAllocator,bad]
  · rfl

def grant (ok : Bool) (m : Memory) := if ok then {m with owners := m.owners+1} else m

structure Granted (mode : Hook) (n : UInt64) (prior after_ : Ledger) (m mid : Memory) (ok : Bool) : Prop where
  paired : Paired after_ (grant ok mid)
  regions : mid.regions = m.regions
  fresh : mid.owners = m.owners
  issued : after_.created = prior.created + (if ok then 1 else 0)
  held : after_.held = prior.held + (if ok then n.toNat else 0)
  released : after_.released = prior.released

variable {policy : RunPolicy} {alloc : Allocator} {l : Ledger} {m : Memory} {kind : Hook} {n : UInt64}

theorem creation (build : Nat → Vive.C.Mapped.Owners.Buffer) (before : Paired l m) (same : Agrees policy alloc l kind n) :
    ∃ ok mid after_, Reference.request policy m n.toNat = (ok,mid) ∧
      Vive.C.Mapped.Owners.create alloc l kind n build =
        (if ok then some (build mid.owners) else none,after_) ∧
      Granted kind n l after_ m mid ok := by
  obtain ⟨attempts,owners,released,held⟩ := before
  by_cases large : Vive.C.Mapped.Owners.limit < n.toNat
  · have nz : n.toNat ≠ 0 := by omega
    have no := (same nz).symm
    simp only [large,↓reduceIte,policyAllocator,held,attempts] at no
    simp only [Reference.request,Vive.C.Mapped.Owners.create,beq_iff_eq,nz,large,no,Bool.false_eq_true,↓reduceIte]
    exact ⟨false,_,_,rfl,rfl,⟨⟨congrArg (·+1) attempts,owners,released,held⟩,rfl,rfl,rfl,rfl,rfl⟩⟩
  simp only [Reference.request,Vive.C.Mapped.Owners.create,Vive.C.Mapped.Owners.ask,if_neg large]
  by_cases z : n.toNat = 0
  · simp only [z,beq_self_eq_true,↓reduceIte,owners]
    exact ⟨true,m,_,rfl,rfl,⟨⟨attempts,congrArg (·+1) owners,released,held⟩,rfl,rfl,rfl,by simp [z,Vive.C.Mapped.Owners.issue],rfl⟩⟩
  have call := same z
  simp only [if_neg large,policyAllocator,held,attempts] at call
  simp only [beq_iff_eq,z,↓reduceIte,call,owners]
  cases ((m.held + n.toNat ≤ policy.maxElements) && (policy.denyAttempt != some m.attempts))
  · exact ⟨false,_,_,rfl,rfl,⟨⟨congrArg (·+1) attempts,rfl,released,held⟩,rfl,rfl,owners.symm,rfl,rfl⟩⟩
  · exact ⟨true,_,_,rfl,rfl,⟨⟨congrArg (·+1) attempts,rfl,released,
      congrArg (·+n.toNat) held⟩,rfl,rfl,congrArg (·+1) owners.symm,rfl,rfl⟩⟩

theorem request {kind : Flavor} (before : Paired l m) (same : Agrees policy alloc l kind n) :
    ∃ ok mid after_, Reference.request policy m n.toNat = (ok,mid) ∧
      Vive.C.Mapped.Owners.allocate alloc l kind n =
        (if ok then some (Vive.C.Mapped.Owners.fresh kind mid.owners n.toNat) else none,after_) ∧
      Granted kind n l after_ m mid ok :=
  creation _ before same

theorem released (before : Paired l m) (size : data.size = words.size) :
    Paired (Vive.C.Mapped.Owners.free l ⟨some token,data⟩) (release (.owner token words) m) := by
  rw [release]
  exact ⟨before.attempts,before.owners,congrArg (·.push token) before.released,by
    change l.held-data.size = m.held-words.size
    rw [size,before.held]⟩

structure Balance (t : Table) (pc : Nat) (l : Ledger) : Prop where
  created : l.created = l.released.size + count t pc
  held : l.held = used t pc

def Closed (l : Ledger) := l.created = l.released.size ∧ l.held = 0

theorem Balance.initial (empty : clear t 0) : Balance t 0 {} := by
  constructor <;> simp [empty.1,empty.2]

theorem Balance.done (ready : Balance t pc l) (empty : clear t pc) : Closed l := by
  constructor
  · simpa [empty.1] using ready.created
  · exact ready.held.trans empty.2

theorem Balance.atNext (ready : Balance t pc l) (kept : Native.MappedC.Owners.same t pc y) : Balance t y l := by
  constructor
  · rw [kept.1]; exact ready.created
  · rw [kept.2]; exact ready.held

theorem Balance.issued (ready : Balance t pc l) (progress : more t pc y n.toNat)
    (got : Granted kind n l l' m mid true) : Balance t y l' := by
  constructor
  · rw [got.issued,got.released,progress.1,ready.created]; simp [Nat.add_assoc]
  · rw [got.held,progress.2,ready.held]; rfl

theorem Balance.refused (ready : Balance t pc l) (no : flow t pc y)
    (got : Granted kind n l l' m mid false) : Balance t y l' := by
  have kept := ready.atNext no.1
  constructor
  · rw [got.issued,got.released,kept.created]; rfl
  · rw [got.held,kept.held]; rfl

theorem Balance.freed (ready : Balance t pc l) (was : more t y pc data.size) :
    Balance t y (Vive.C.Mapped.Owners.free l ⟨some token,data⟩) := by
  obtain ⟨_,_⟩ := ready
  obtain ⟨_,_⟩ := was
  constructor <;> simp [Vive.C.Mapped.Owners.free] <;> omega

end ViveProofs.ABI.Mapped.Owners
