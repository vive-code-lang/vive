-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inline.Credit

/-! The cost of all reads at a level plus the remaining credit never exceeds the credit available when the level began. -/
namespace ViveProofs.Cost.Inline

open Vive.Core Vive.Core.Check.Inline

open Worklist (weight weight_append)

private theorem gather {rows : Array Record} {known : Known} (level : Nat) (cost : Fin rows.size → Nat)
    (xs : List (Fin rows.size)) (b : Batch rows.size) (ok : Blocked rows known b.waiting) :
    let after := (xs.foldl (scan rows known level) b).waiting
    Blocked rows known after ∧ debt rows cost after ≤ debt rows cost b.waiting + weight cost xs := by
  induction xs generalizing b with
  | nil => exact ⟨ok,Nat.le_refl _⟩
  | cons i xs ih =>
    let prior := scan rows known level b i
    have one : Blocked rows known prior.waiting ∧ debt rows cost prior.waiting ≤ debt rows cost b.waiting + cost i := by
      unfold prior scan
      cases h : inspect known rows[i]
      · exact ⟨ok.delayed i h,debt_delay ..⟩
      exact ⟨ok,Nat.le_add_right ..⟩
    obtain ⟨kept,rest⟩ := ih prior one.1
    refine ⟨kept,?_⟩
    change debt rows cost (xs.foldl _ prior).waiting ≤ debt rows cost b.waiting + (cost i + weight cost xs)
    exact Nat.le_trans rest (by rw [←Nat.add_assoc]; exact Nat.add_le_add_right one.2 _)

private theorem prices (rows : Array Record) (fee) (known) (xs) :
    weight (price rows fee known) xs = weight fee xs + weight (reserve rows fee known) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [Worklist.weight_cons,price,ih]; omega

private theorem resume (rows : Array Record) (fee) (xs : List (Fin rows.size × List Bool)) (s : State rows.size)
    (ok : Blocked rows s.known s.waiting) :
    let after := xs.foldl (wake rows) s
    Blocked rows after.known after.waiting ∧ credit rows fee after ≤ credit rows fee s := by
  induction xs generalizing s with
  | nil => exact ⟨ok,Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨ready,charge⟩ := ih (wake rows s x) (ok.delivered _ _)
    exact ⟨ready,Nat.le_trans charge (delivery rows fee s ok x)⟩

theorem paid {rows : Array Record} (fee) {s : State rows.size} (ok : Blocked rows s.known s.waiting) :
    let after := next rows s
    Blocked rows after.known after.waiting ∧ credit rows fee after + weight fee s.pending.toList ≤ credit rows fee s := by
  let cost := reserve rows fee s.known
  let out := batch rows s
  let reset : State rows.size := {pending:=#[],known:=s.known,waiting:=out.waiting,rank:=out.rank,level:=s.level+1}
  have in_ := gather s.level cost s.pending.toList {waiting:=s.waiting,rank:=s.rank} ok
  rw [Array.foldl_toList] at in_
  have queued := resume rows fee out.ready.toList reset in_.1
  rw [Array.foldl_toList] at queued
  have kept : credit rows fee (next rows s) ≤ credit rows fee reset := queued.2
  have stored : debt rows cost out.waiting ≤ debt rows cost s.waiting + weight cost s.pending.toList := in_.2
  have start : credit rows fee reset = debt rows cost out.waiting := Nat.zero_add _
  have total : credit rows fee s = weight fee s.pending.toList + weight cost s.pending.toList + debt rows cost s.waiting :=
    congrArg (·+debt rows cost s.waiting) (prices ..)
  exact ⟨queued.1,by omega⟩

end ViveProofs.Cost.Inline
