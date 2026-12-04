-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Returned

/-!
# Moving a measured field through a record

The first field of a two-field record can hold the collection
being drained. Unpacking publishes that component in the
designated vacant local. Packing it publishes its current
measure in the record. The other component may change.
-/
namespace ViveProofs.Ownership.Termination
open Vive.Core Reference

def enclosed (w : Weight) : Weight
  | some (.record vs) => w vs.head?
  | _ => 0

variable {w : Weight} {g : Checked} {q : CheckedProc}

theorem unpacked (bound : i < s.size) (vacant : s[i]! = none) (apart : i ≠ j) (outside : root ≠ i)
    (run : runOp policy s m (.unpack root [i,j]) = .ok out) : w out.slots[i]! = enclosed w s[root]! := by
  simp only [runOp] at run
  obtain ⟨record,live,generated⟩ := Result.bind_ok run
  have old := FrameOccupancy.Composition.source_slot live
  split at generated
  · rename_i fields
    cases generated
    rw [old]
    cases fields with
    | nil =>
      simp only [enclosed,List.head?,List.zip_nil_right,List.foldl_nil]
      rw [←vacant]
      simp [getElem!_def,Array.set!_eq_setIfInBounds,outside]
    | cons x xs =>
      cases xs <;> simp [enclosed,getElem!_def,Array.set!_eq_setIfInBounds,Ne.symm apart,bound]
  · contradiction

theorem packed (run : runOp policy s m (.pack root [i,j]) = .ok out) : enclosed w out.slots[root]! ≤ w s[i]! := by
  simp only [runOp,List.mapM_cons] at run
  obtain ⟨items,ok,generated⟩ := Result.bind_ok run
  obtain ⟨a,got,more⟩ := Result.bind_ok ok
  obtain ⟨tail,_,final⟩ := Result.bind_ok more
  cases final
  cases generated
  have old := FrameOccupancy.Composition.source_slot got
  rw [old]
  by_cases bound : root < s.size
  · simp [enclosed,getElem!_def,Array.set!_eq_setIfInBounds,bound]
  · rw [getElem!_neg _ _ (by simpa using bound)]
    exact Nat.zero_le _

theorem Turn.unpacked (turn : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.unpack root [i,j]) y n))
    (bound : i < s.size) (vacant : s[i]! = none) (apart : i ≠ j) (outside : root ≠ i) :
    dst = y ∧ w t[i]! = enclosed w s[root]! := by
  cases turn with
  | jump hit | refused hit _ | reply hit _ _ => rw [site] at hit; cases hit
  | op hit raw =>
    cases Option.some.inj (hit.symm.trans site)
    have yes := (runOp_outcome raw).resolve_right (by intro bad; cases bad)
    exact ⟨by simp [yes],Termination.unpacked bound vacant apart outside raw⟩

theorem Turn.packed (turn : Turn g q pc s dst t) (site : q.code[pc]? = some (.step (.pack root [i,j]) y n)) :
    dst = y ∧ enclosed w t[root]! ≤ w s[i]! := by
  cases turn with
  | jump hit | refused hit _ | reply hit _ _ => rw [site] at hit; cases hit
  | op hit raw =>
    cases Option.some.inj (hit.symm.trans site)
    have yes := (runOp_outcome raw).resolve_right (by intro bad; cases bad)
    exact ⟨by simp [yes],Termination.packed raw⟩

theorem Leaves.returned (site : q.code[pc]? = some (.ret b)) (run : Leaves g q bit out pc s) : bit = b ∧ s = out := by
  cases run with
  | here hit => cases Option.some.inj (hit.symm.trans site); exact ⟨rfl,rfl⟩
  | step t _ => have := t.present; simp [edges,site,Instr.successors,Instr.edges] at this

theorem Leaves.advance (run : Leaves g q bit out pc s) (site : q.code[pc]? = some (.step op y n)) :
    ∃ dst t, Turn g q pc s dst t ∧ Leaves g q bit out dst t := by
  cases run with
  | here hit => rw [site] at hit; cases hit
  | step t rest => exact ⟨_,_,t,rest⟩

end ViveProofs.Ownership.Termination
