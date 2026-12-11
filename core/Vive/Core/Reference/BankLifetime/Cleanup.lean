-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Rules
import Vive.Core.Reference.BankLifetime.Saved

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation physical_at)
open System (Row)

open Scheduler (Sweep restoreRow)
open Interleaving.Hosted (step_rows step_size)

private theorem sweep (d : Proc) (rs : Array Row) (xs : List (Slot × Nat))
    (before : Sweep (Array Row)) (same : before.rows.size = rs.size) :
    let after := (xs.map (ValueInputs.bankSlot d)).foldl (Sweep.step (restoreRow rs)) before
    after.rows.size = rs.size ∧
      ∀ i : Nat, after.rows[i]? = if kept d xs i then rs[i]? else before.rows[i]? := by
  induction xs generalizing before with
  | nil => exact ⟨same, by simp [kept]⟩
  | cons pair xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    obtain ⟨size, last⟩ := ih _ ((step_size rs before (ValueInputs.bankSlot d pair)).trans same)
    refine ⟨size, ?_⟩
    intro i
    rw [last, step_rows]
    simp only [ValueInputs.bankSlot, restoreRow, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
    by_cases eq : pair.2 = i
    · cases ret : ValueInputs.retained d i <;> simp [kept,eq,ret,Array.set!_eq_setIfInBounds]
      rw [Array.getElem?_setIfInBounds,if_pos rfl,same]
      by_cases room : i < rs.size
      · simp [room]
      · simp [room,getElem?_neg rs i room]
    · have rest_ : kept d (pair :: xs) i ↔ kept d xs i := by simp [kept,Ne.symm eq]
      by_cases keep : kept d xs i
      · rw [if_pos keep,if_pos (rest_.mpr keep)]
      · rw [if_neg keep,if_neg (mt rest_.mp keep)]
        cases ret : ValueInputs.retained d pair.2 <;> simp [eq,Array.set!_eq_setIfInBounds]

private theorem banks {a b : Activation} (ran : Scheduler.runBank cfg a w .cleanup y n = .ok (.active b,z)) :
    b.banks.size = a.banks.size ∧ ∀ i : Nat,
      b.banks[i]? = if kept a.frame.proc.decl a.frame.proc.decl.slots.zipIdx i then a.banks[i]? else
        (row? a i).map Row.kill := by
  simp only [Scheduler.runBank,IR.BankOp.model,System.exec,Option.pure_def,if_true] at ran
  cases ran
  let d := a.frame.proc.decl
  let rows := ((Scheduler.physical a.frame.slots a.banks).map Row.kill).toArray
  obtain ⟨size, old⟩ := sweep d a.banks d.slots.zipIdx ⟨rows, w.memory, a.frame.slots⟩ (by simp [rows])
  exact ⟨size, fun i => by simpa [Scheduler.sweep, ValueInputs.foldBanks, ValueInputs.bankLayout, row?, d, rows] using old i⟩

theorem cleanedSlots {a b : Activation} (all : Cleans a.frame.proc.decl a.banks.size)
    (ran : Scheduler.runBank cfg a w .cleanup y n = .ok (.active b,z)) :
    b.banks.size = a.banks.size ∧ Fixed a.frame.slots a.banks b.frame.slots b.banks := by
  obtain ⟨length,state⟩ := banks ran
  have slots : b.frame.slots = moveArgs a.frame.slots (Provider.cleanup a.frame.proc.decl) := by
    cases Interleaving.Hosted.bank_step ran with
    | advance observed _ _ => cases observed; rfl
  refine ⟨length,?_⟩
  intro i t found
  have room := (Array.getElem?_eq_some_iff.mp found).1
  rw [length] at room
  let row := a.banks[i]
  have old : a.banks[i]? = some row := getElem?_pos _ i room
  refine ⟨row,old,?_⟩
  rw [state] at found
  rw [slots,moveArgs_value]
  by_cases keep : kept a.frame.proc.decl a.frame.proc.decl.slots.zipIdx i
  · simp [keep,old] at found
    subst t
    split <;> first | exact .same _ _ | exact ⟨rfl,rfl,by simp⟩
  · have gone := (all ⟨i,room⟩).resolve_left keep
    simp only [keep,if_false,row?,physical_at,old,Option.map_some'] at found
    cases Option.some.inj found
    rw [if_pos gone]
    obtain ⟨name,ptr⟩ := overlay_name row a.frame.slots[i]!
    exact ⟨name.symm,ptr.symm,by simp⟩

theorem cleaned {a b : Activation} (all : Cleans a.frame.proc.decl a.banks.size)
    (ran : Scheduler.runBank cfg a w .cleanup y n = .ok (.active b,z)) :
    b.banks.size = a.banks.size ∧ Later a b := by
  obtain ⟨size,fixed⟩ := cleanedSlots all ran
  exact ⟨size,fixed.evolution⟩

end Vive.Core.Reference.BankLifetime
