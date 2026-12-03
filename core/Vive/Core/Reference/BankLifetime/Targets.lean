-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Storage
import Vive.Core.Reference.Interleaving.ByteSteps

namespace Vive.Core.Reference.BankLifetime
open FrameOccupancy.Composition (layout Layout Shaped)
open Interleaving.Hosted (Stored)
variable {ss us : Slots} {ids : List Nat} {i j : Nat}

/-- Values extracted from storage can become direct owners only at
    these destinations. A typed result rules that out for other layouts. -/
def destinations : Op → Option (List Nat)
  | .unpack _ fields | .caseOf _ _ fields _ => some fields
  | .scalar d _ | .take _ d | .stake _ _ d | .exchangeField _ _ _ d | .compactNext _ d | .compactNextBack _ d => some [d]
  | _ => none

private def ExceptAt (ids : List Nat) (ss us : Slots) := ∀ i ∉ ids, Grows ss[i]! us[i]!

private theorem ExceptAt.refl : ExceptAt ids ss ss := fun _ _ => .same _

private theorem ExceptAt.install (h : ExceptAt ids ss us) (here : j ∈ ids) :
    ExceptAt ids ss (us.set! j v) := by
  intro i absent
  rw [Ownership.set_other _ _ (show j ≠ i from fun e => absent (e ▸ here))]
  exact h i absent

private theorem changed (h : nonOwner v) : ExceptAt ids ss (ss.set! i v) := by
  intro j _
  apply Retains.set (i := i) (ss := ss) (v := v)
  rintro _ _ rfl; contradiction

private theorem output_one : ExceptAt [i] ss (ss.set! i v) := ExceptAt.refl.install (by simp)

private theorem output_two (h : nonOwner v) : ExceptAt [j] ss ((ss.set! i v).set! j w) :=
  (changed h).install (by simp)

private theorem fields (base : ExceptAt ids ss us) (xs : List Value) (f : Value → Value) :
    ExceptAt ids ss ((ids.zip xs).foldl (fun (slots : Slots) (i,v) => slots.set! i (some (f v))) us) := by
  apply (ids.zip xs).foldlRecOn (motive := ExceptAt ids ss) _ base
  intro out prev pair at_
  rcases pair with ⟨k,v⟩
  obtain ⟨j,inside,eq⟩ := List.getElem_of_mem at_
  have index := congrArg Prod.fst eq
  rw [List.getElem_zip] at index
  exact prev.install (List.mem_of_getElem index)

set_option maxHeartbeats 600000 in
theorem results (places : destinations op = some ids) (raw : runOp policy ss m op = .ok out) :
    ExceptAt ids ss out.slots := by
  cases op <;> cases places
  case unpack =>
    obtain ⟨_,_,done⟩ := Result.bind_ok raw
    split at done <;> try contradiction
    cases done
    exact fields (changed rfl) _ id
  case caseOf src tag borrowed =>
    obtain ⟨⟨_,_⟩,_,done⟩ := Result.bind_ok raw
    dsimp only at done
    split at done
    · cases done; exact .refl
    · cases done
      cases borrowed
      · exact fields (changed rfl) _ id
      · exact fields .refl _ Value.reference
  all_goals
    apply (show Result.Ensures (fun e : Effect => ExceptAt _ ss e.slots) _ → _ from by
      intro h; unfold Result.Ensures at h; exact h _ raw)
    simp only [runOp]
    repeat' first
      | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
      | exact .refl
      | exact output_one
      | exact output_two rfl
      | intro _
      | split

def nonOwning (p : Checked) (q : CheckedProc) (i : Nat) :=
  let result := layout p.records (Check.slotAt q.decl i).ty
  result != .owner && result != .value

def onlyValues (p : Checked) (q : CheckedProc) (op : Op) :=
  (destinations op).any (List.all · (nonOwning p q))

theorem stored_nonOwning (shape : Stored p q ss) (kind : nonOwning p q i)
    (slot : ss[i]! = some (.owner token xs)) : False := by
  have holds := shape i _ slot
  simp only [nonOwning,Bool.and_eq_true,bne_iff_ne] at kind
  generalize layout p.records (Check.slotAt q.decl i).ty = ty at kind holds
  cases holds <;> simp at kind

theorem targets_retain (allowed : onlyValues p q op) (raw : runOp policy ss m op = .ok out)
    (shape : Stored p q out.slots) : Retains ss out.slots := by
  cases targets : destinations op <;> simp only [onlyValues,targets,Option.any_some,Option.any_none] at allowed
  · contradiction
  rename_i ids
  intro i
  by_cases at_ : i ∈ ids
  · have kind := List.all_eq_true.mp allowed i at_
    intro token xs slot
    exact (stored_nonOwning shape kind slot).elim
  · exact results targets raw i at_

end Vive.Core.Reference.BankLifetime
