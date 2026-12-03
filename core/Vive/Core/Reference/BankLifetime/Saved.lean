-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Updates

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation)
open System (Row)
variable {a b : Activation} {i : Nat}

private theorem restore_stamp {r t : Row} (ran : r.restore? = some (v,t)) : stamp t = stamp r := by
  unfold Row.restore? at ran
  split at ran <;> cases ran
  rfl

private theorem word (ss : Slots) (rows : List Row) :
    Fixed ss rows.toArray (ss.set! i (some (.word v))) (System.putWord rows i w).toArray := by
  intro j t got
  simp only [List.getElem?_toArray,System.putWord,List.getElem?_modify] at got
  obtain ⟨r,at_,eq⟩ := Option.map_eq_some.mp got
  refine ⟨r,by simpa using at_,?_⟩
  by_cases dst : i = j
  · subst j
    simp at eq; subst t
    refine ⟨rfl,rfl,?_⟩
    rw [CallInventory.value_eq_join (ss.set! i _),Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,if_pos rfl]
    split <;> simp
  · simp [dst] at eq
    subst t
    rw [Ownership.set_other _ _ dst]
    exact .same _ _

theorem restoredSlots (ran : Scheduler.runBank cfg a w (.restore i k) y n = .ok (.active b,z)) :
    b.banks.size = a.banks.size ∧ Fixed a.frame.slots a.banks b.frame.slots b.banks := by
  simp only [Scheduler.runBank,IR.BankOp.model,System.exec] at ran
  cases entry : (Scheduler.physical a.frame.slots a.banks)[k]? <;> simp only [entry,bind,Option.bind] at ran
  · contradiction
  rename_i row
  cases restored : row.restore? with
  | none =>
    simp only [restored,Option.pure_def,Bool.false_eq_true,↓reduceIte] at ran
    cases ran
    have rebuilt : Rebuilt a (Scheduler.physical a.frame.slots a.banks).toArray := by simp [Rebuilt]
    exact ⟨rebuilt.width,rebuilt.fixed (.same _)⟩
  | some pair =>
    obtain ⟨value,out⟩ := pair
    have same := noNewStamp entry (restore_stamp restored)
    let rows := (Scheduler.physical a.frame.slots a.banks).set k out
    have rebuilt : Rebuilt a rows.toArray := by simpa [Rebuilt,rows] using same
    have prior := rebuilt.fixed (b := continued a y a.frame.slots rows.toArray) (.same _)
    simp only [restored,Option.pure_def,if_true] at ran
    split at ran <;> try contradiction
    cases ran
    exact ⟨by simp [Scheduler.physical,System.putWord],Fixed.trans prior (word _ _)⟩

theorem restored (ran : Scheduler.runBank cfg a w (.restore i k) y n = .ok (.active b,z)) :
    b.banks.size = a.banks.size ∧ Later a b := by
  obtain ⟨size,fixed⟩ := restoredSlots ran
  exact ⟨size,fixed.evolution⟩

end Vive.Core.Reference.BankLifetime
