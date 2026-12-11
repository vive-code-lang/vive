-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Refusal
import Vive.Core.RangeReference
import Vive.Core.ScalarInputs.Forwarding
import ViveProofs.Ownership.Termination.Propagation.Facts

/-!
# Normal and refused primitive transitions

The successor relation covers every successful reference
step. An unclassified primitive forgets just its potential
writes. All refused operations preserve the incoming slots.
These rules quantify over policy and memory.
-/
namespace ViveProofs.Ownership.Termination.Propagation
open Vive.Core Reference

abbrev Options (α : Type) := List (α × Store)
def Outcome (xs : Options α) (key : α) (s : Slots) := ∃ t, (key,t) ∈ xs ∧ Fits t s

variable {s t : Store} {op : Op}

theorem Outcome.one (a : Fits t slots) : Outcome [(key,t)] key slots := ⟨t,by simp,a⟩

def Ensures (s : Store) (op : Op) (claim : Effect → Prop) :=
  ∀ {slots policy m out}, Fits s slots → runOp policy slots m op = .ok out → claim out

structure Primitive (s : Store) (op : Op) where
  possibilities : Options Bool
  covers : Ensures s op (fun out => Outcome possibilities out.ok out.slots)

def both (s t : Store) (possible : Bool) := if possible then [(true,t),(false,s)] else [(true,t)]

def success (s : Store) (op : Op) (t : Store) (valid : Ensures s op (fun out => out.ok → Fits t out.slots)) : Primitive s op :=
  ⟨both s t op.canTakeFailure,by
    intro slots _ _ out ok raw
    cases bit : out.ok
    · have h : op.canTakeFailure := (runOp_outcome raw).resolve_left (by simp [bit])
      exact ⟨s,by simp [both,h],(runOp_refused raw bit).symm ▸ ok⟩
    · exact ⟨t,by cases op.canTakeFailure <;> simp [both],valid ok raw bit⟩⟩

def certain (s : Store) (op : Op) (b : Bool) (t : Store) (valid : Ensures s op (fun out => out.ok = b ∧ Fits t out.slots)) :
    Primitive s op :=
  ⟨[(b,t)],by
    intro _ _ _ _ ok raw
    obtain ⟨rfl,h⟩ := valid ok raw
    exact Outcome.one h⟩

def forget (s : Store) (op : Op) : Store :=
  Array.ofFn fun i : Fin s.size => if ScalarInputs.untouched i op then s[i.val]! else .any

theorem forgotten : Ensures s op (fun out => Fits (forget s op) out.slots) := by
  intro slots _ _ out fit raw
  apply Fits.of_each (by simp [forget,fit.size,run_size raw])
  intro i h
  rw [getElem!_pos (forget s op) i h]
  simp only [forget,Array.getElem_ofFn]
  split
  next ok =>
    simpa only [getElem!_def,Range.preservesSlot_sound raw ok] using fit.at_ i
  next => exact .any

def fallback (s : Store) (op : Op) : Primitive s op :=
  success s op (forget s op) (fun fit raw _ => forgotten fit raw)

abbrev Reader := (s : Store) → (op : Op) → Option (Primitive s op)

end ViveProofs.Ownership.Termination.Propagation
