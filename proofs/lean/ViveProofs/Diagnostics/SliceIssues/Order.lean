-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

/-! Ordered rejection in a stateful traversal of declarations or rows. -/
namespace ViveProofs.Diagnostics.SliceIssues
open Vive.Core

variable {α σ : Type}

/-- Exact prefix of a stateful scan up to its first rejected item. -/
inductive Stopped (f : σ → α → Result σ) : List α → σ → Nat → α → σ → String → Prop
  | here (bad : f s x = .error msg) : Stopped f (x::xs) s 0 x s msg
  | next (okay : f s y = .ok t) (stop : Stopped f ys t i x v msg) : Stopped f (y::ys) s (i+1) x v msg

variable {f : σ → α → Result σ} {xs : List α} {msg : String}

namespace Stopped

theorem item (h : Stopped f xs s i x v msg) : xs[i]? = some x := by
  induction h with
  | here => rfl
  | next _ _ ih => exact ih

theorem state (h : Stopped f xs s i x v msg) : (xs.take i).foldlM f s = .ok v := by
  induction h with
  | here => rfl
  | next ok _ ih => rw [List.take_succ_cons,List.foldlM_cons,ok]; exact ih

theorem before (h : Stopped f xs s i x v msg) (earlier : j ≤ i) : ∃ t, (xs.take j).foldlM f s = .ok t := by
  induction h generalizing j with
  | here => cases Nat.eq_zero_of_le_zero earlier; exact ⟨_,rfl⟩
  | next ok _ ih =>
    cases j with
    | zero => exact ⟨_,rfl⟩
    | succ j => rw [List.take_succ_cons,List.foldlM_cons,ok]; exact ih (by omega)

theorem cause (h : Stopped f xs s i x v msg) : f v x = .error msg := by
  induction h with
  | here h => exact h
  | next _ _ ih => exact ih

theorem unique (a : Stopped f xs s i x v msg) (b : Stopped f xs s j y w error_) :
    i = j ∧ x = y ∧ v = w ∧ msg = error_ := by
  induction a generalizing j y w error_ with
  | here bad =>
    cases b with
    | here why => exact ⟨rfl,rfl,rfl,Except.error.inj (bad.symm.trans why)⟩
    | next ok _ => rw [bad] at ok; contradiction
  | next ok _ ih =>
    cases b with
    | here bad => rw [bad] at ok; contradiction
    | next got stop =>
      cases Except.ok.inj (ok.symm.trans got)
      obtain ⟨rfl,equalities⟩ := ih stop
      exact ⟨rfl,equalities⟩

theorem result (h : Stopped f xs s i x v msg) : xs.foldlM f s = .error msg := by
  induction h with
  | here bad => rw [List.foldlM_cons,bad]; rfl
  | next ok _ ih => rw [List.foldlM_cons,ok]; exact ih

end Stopped

theorem stopped (err : xs.foldlM f s = .error msg) : ∃ i x v, Stopped f xs s i x v msg := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldlM_cons] at err
    cases saw : f s x with
    | error e =>
      rw [saw] at err
      cases err
      exact ⟨_,_,_,.here saw⟩
    | ok t =>
      rw [saw] at err
      obtain ⟨_,_,_,reject⟩ := ih err
      exact ⟨_,_,_,.next saw reject⟩

end ViveProofs.Diagnostics.SliceIssues
