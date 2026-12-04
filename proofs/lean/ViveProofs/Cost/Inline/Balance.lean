-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Waiting

/-! Each productive round retires its ready rows. If none were ready the next queue is empty. The resulting measure bounds every run of the scheduler. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Worklist (weight)

def mass (rows : Array Record) (s : State rows.size) :=
  s.pending.size + debt rows (fun _=>1) s.waiting

private def held (rows : Array Record) (b : Batch rows.size) := b.ready.size + debt rows (fun _=>1) b.waiting

private theorem scanned (rows : Array Record) (known level) (xs : List (Fin rows.size)) (b : Batch rows.size) :
    held rows (xs.foldl (scan rows known level) b) ≤ held rows b + xs.length := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [List.foldl_cons,List.length_cons]
    apply Nat.le_trans (ih _)
    simp only [scan,held]
    cases inspect known rows[i] with
    | ok _ => simp only [Array.size_push];omega
    | error n =>
      have paid := debt_delay rows (fun _=>1) b.waiting n i
      dsimp only at paid ⊢
      omega

private theorem awakens (rows : Array Record) (s : State rows.size) (x : Fin rows.size × List Bool) :
    mass rows (wake rows s x) = mass rows s := by
  have paid := debt_wake rows (fun _=>1) s.waiting x.1
  rw [Worklist.weight_one] at paid
  have added (a : Array (Fin rows.size)) (bs : List (Fin rows.size)) : (a ++ bs).size = a.size + bs.length := by
    have e := congrArg List.length (Array.toList_appendList (xs:=a) (l:=bs))
    simpa only [Array.length_toList,List.length_append] using e
  simp only [mass,wake,added]
  omega

private theorem install (rows : Array Record) (s : State rows.size) (xs : List (Fin rows.size × List Bool)) :
    mass rows (xs.foldl (wake rows) s) = mass rows s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,awakens]

theorem balance (rows : Array Record) (s : State rows.size) :
    mass rows (next rows s) + (batch rows s).ready.size ≤ mass rows s := by
  have scan_ := scanned rows s.known s.level s.pending.toList {waiting := s.waiting,rank := s.rank}
  rw [Array.foldl_toList,Array.length_toList] at scan_
  change held rows (batch rows s) ≤ 0 + debt rows (fun _=>1) s.waiting + s.pending.size at scan_
  rw [next,←Array.foldl_toList,install]
  simp only [mass,held,Array.size_empty] at scan_ ⊢
  omega

theorem idle (rows : Array Record) (s : State rows.size) (none_ : (batch rows s).ready.size = 0) :
    (next rows s).pending.isEmpty := by
  simp [next,Array.size_eq_zero_iff.mp none_]

def measure (rows : Array Record) (s : State rows.size) :=
  2 * mass rows s + (if s.pending.isEmpty then 0 else 1)

theorem decrease (rows : Array Record) (s : State rows.size) (run : ¬ s.pending.isEmpty) :
    measure rows (next rows s) < measure rows s := by
  have h := balance rows s
  unfold measure
  simp only [if_neg run]
  split
  · omega
  rename_i live
  have ready : (batch rows s).ready.size ≠ 0 := fun no_=>live (idle rows s no_)
  omega

end ViveProofs.Cost.Inline
