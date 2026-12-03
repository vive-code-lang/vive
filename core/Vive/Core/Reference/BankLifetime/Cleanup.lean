-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Saved

namespace Vive.Core.Reference.BankLifetime
open Scheduler (Activation)
open System (Row)

private abbrev Rows := MProd (Array Row) (MProd Memory Slots)

private def kept (d : Proc) (xs : List (Slot × Nat)) (i : Nat) : Prop :=
  i ∈ xs.map Prod.snd ∧ ValueInputs.retained d i

private instance (d xs i) : Decidable (kept d xs i) := by unfold kept; infer_instance

/-- Every slot inspected as an owner at this cleanup is either restored
    from a retained bank or cleared. -/
def Cleans (d : Proc) (width : Nat) :=
  ∀ i : Fin width, kept d d.slots.zipIdx i.val ∨ i.val ∈ Provider.cleanup d

instance (d width) : Decidable (Cleans d width) := by unfold Cleans; infer_instance

private theorem sweep (d : Proc) (rs : Array Row) (xs : List (Slot × Nat))
    {update : Slot × Nat → Rows → Result (ForInStep Rows)} (same : before.fst.size = rs.size)
    (ran : forIn xs before update = .ok after)
    (one : ∀ pair s tick, update pair s = .ok tick →
      ∃ t, tick = .yield t ∧ t.fst = if ValueInputs.retained d pair.2
        then s.fst.set! pair.2 (rs[pair.2]?.getD (Row.empty 0)) else s.fst) :
    after.fst.size = rs.size ∧
      ∀ i : Nat, after.fst[i]? = if kept d xs i then rs[i]? else before.fst[i]? := by
  induction xs generalizing before with
  | nil => cases ran; exact ⟨same,by simp [kept]⟩
  | cons pair xs ih =>
    rw [List.forIn_cons] at ran
    obtain ⟨_,wrote,rest⟩ := Result.bind_ok ran
    obtain ⟨mid,rfl,change⟩ := one _ _ _ wrote
    obtain ⟨size,last⟩ := ih (by rw [change]; split <;> simp [Array.set!_eq_setIfInBounds,same]) rest
    refine ⟨size,?_⟩
    intro i
    rw [last,change]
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
  obtain ⟨endState,loop,done⟩ := Result.bind_ok ran
  cases done
  obtain ⟨size,old⟩ := sweep a.frame.proc.decl a.banks _ (by simp [Scheduler.physical]) loop (by
    intro item s t change
    simp only [pure_bind] at change
    split at change
    · rename_i keep
      simp only [keep,if_true]
      cases change
      refine ⟨_,rfl,?_⟩
      simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]; rfl
    rename_i remove
    simp only [remove,if_false]
    split at change
    · cases value : s.snd.snd[item.2]! <;> simp only [value] at change <;> cases change <;> exact ⟨_,rfl,rfl⟩
    · cases change; exact ⟨_,rfl,rfl⟩)
  exact ⟨size,fun i => by simpa [row?] using old i⟩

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
  rw [slots,Ownership.move_at]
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
