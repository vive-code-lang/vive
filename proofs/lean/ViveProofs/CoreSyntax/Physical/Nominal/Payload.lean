-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Nominal.Fields
import ViveProofs.CoreSyntax.Resolved.Header

/-! A variant alternative has an identifier tag and a sequence
    of live fields with unique names and resolved payload types. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core (Slot TypeScope)
open Vive.Frontend (RecordSource)
open Vive.Frontend.RecordSource (Arm readArm)
open Header (bind_iff)

def Initialized (ss : List Slot) := ∀ s ∈ ss, s.live ∧ s.origins = none

def Payload (scope : TypeScope) (r : RecordSource) (words : List String) (ss : List Slot) :=
  Slots scope r.params r.location words ss ∧ (ss.map (·.name)).Nodup ∧ Initialized ss

def Case (scope : TypeScope) (r : RecordSource) (words : List String) (a : Arm) :=
  ∃ args, words = a.1 :: args ∧ Header.Name a.1 ∧ Payload scope r args a.2

private theorem live (ss : List Slot) : ss.all (fun s => s.live && s.origins.isNone) ↔ Initialized ss := by
  simp [Initialized]

theorem arm_iff (scope : TypeScope) : readArm scope.resolve raw tags words = .ok a ↔
    a.1 ∉ tags ∧ Case scope raw words a := by
  cases words with
  | nil => simp [readArm,Case,throw]
  | cons n ws =>
    simp only [readArm,bind_iff,Header.identifier_iff]
    constructor
    · rintro ⟨tag,⟨name,eq⟩,done⟩
      subst tag
      by_cases prior : tags.contains n
      · simp [prior,throw,bind,Except.bind] at done
      simp only [prior,Bool.false_eq_true,if_false,pure_bind,bind_iff] at done
      obtain ⟨ss,slots,_,distinct_,done⟩ := done
      split at done
      · rename_i fit
        cases done
        exact ⟨prior,ws,rfl,name,(slots_iff _).mp slots,Vive.Identifier.distinct_iff.mp distinct_,(live _).mp fit⟩
      · contradiction
    · rintro ⟨fresh,_,e,name,slots,unique,init⟩
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      refine ⟨_,⟨name,rfl⟩,?_⟩
      have no : tags.contains a.1 = false := Bool.eq_false_iff.mpr fresh
      simp only [no,Bool.false_eq_true,if_false,pure_bind,bind_iff]
      exact ⟨_,(slots_iff _).mpr slots,(),Vive.Identifier.distinct_iff.mpr unique,by simp [(live _).mpr init]; rfl⟩

end ViveProofs.CoreSyntax.Physical.Nominal
