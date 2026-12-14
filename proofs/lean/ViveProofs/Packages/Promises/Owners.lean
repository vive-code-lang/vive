-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Promises
import Vive.Core.Result.Lists
import ViveProofs.Packages.Codec.Worker

namespace ViveProofs.Packages.Contracts
open Lean Vive.Core Vive.Compiler.Package

def Owners (old cur : List OwnerRead) : Prop :=
  ∀ r ∈ old, ∃ n ∈ cur, n.position = r.position ∧ n.withoutDestinations ⊆ r.withoutDestinations

def OwnerRows (old cur : Json) : Prop :=
  ∃ a b, fromJson? old = .ok a ∧ fromJson? cur = .ok b ∧ Owners a b

theorem ownerRows (a b : List OwnerRead) : OwnerRows (toJson a) (toJson b) ↔ Owners a b := by
  simp [OwnerRows,Codec.Roundtrip.restored]

theorem checkOwners : Promises.checkOwners old cur msg = .ok () ↔ OwnerRows old cur := by
  unfold Promises.checkOwners OwnerRows
  cases l : fromJson? (α := List OwnerRead) old <;>
    cases r : fromJson? (α := List OwnerRead) cur <;>
    simp only [bind,Except.bind] <;> try simp
  erw [Result.forM_ok_iff]
  simp [Owners,OwnerRead.coveredBy,pure,Except.pure,throw]
  rfl

/-- A subset check preserves every previously allowed substitution. -/
def Granted (rows : List OwnerRead) (input : Nat) (plain : Nat → Prop) :=
  ∃ r ∈ rows, r.position = input ∧ ∀ k ∈ r.withoutDestinations, plain k

theorem grants : Owners prior next ↔ ∀ i plain, Granted prior i plain → Granted next i plain := by
  constructor
  · rintro all i plain ⟨r,member,pos,ok⟩
    obtain ⟨s,found,same,weaker⟩ := all r member
    exact ⟨s,found,same.trans pos,fun k hk => ok k (weaker hk)⟩
  · intro all r member
    obtain ⟨s,found,same,weaker⟩ := all r.position (· ∈ r.withoutDestinations) ⟨r,member,rfl,fun _ hk => hk⟩
    exact ⟨s,found,same,fun {_} hk => weaker _ hk⟩

/-- The same comparison covers a single input at an unreachable growing call. -/
theorem coveredBy (r : OwnerRead) (available : List OwnerRead) :
    r.coveredBy available ↔ ∀ i plain, Granted [r] i plain → Granted available i plain := by
  rw [← grants]
  simp [OwnerRead.coveredBy,Owners]
  rfl

theorem OwnerRows.trans (a : OwnerRows old mid) (b : OwnerRows mid cur) : OwnerRows old cur := by
  obtain ⟨x,y,left,center,first⟩ := a
  obtain ⟨w,z,same,right,second⟩ := b
  cases Except.ok.inj (center.symm.trans same)
  exact ⟨x,z,left,right,grants.mpr fun i plain h => grants.mp second i plain (grants.mp first i plain h)⟩

end ViveProofs.Packages.Contracts
