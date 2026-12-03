-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskPair.Cooperative.Poll

/-! A completed polling callback on zero has observed a
    nonzero token after a finite number of clear loads.
    The positive-input path performs no token load. -/
namespace Vive.Core.Reference.Library.TaskPair.Cooperative

open Dialogue (Env Method Cell Cells Target Script Replies itemAt)
open Dialogue.Scheduled (Summary Route Needs calls prior return_)
open TaskGroup (Atomic atomic?)
open TaskGroup.Scheduled (Mark Publication)
open Interleaving.CallTree (Selection select?)
open Interleaving.Hosted (Driver)
open Cancellation (packed)
open TaskGroup.Lane (outcome)
open TaskGroup.Lane (arg)
open TaskGroup.Scheduled (signalled)
open Dialogue.Scheduled (call)
variable {q : CheckedProc} {d : Driver σ} {e : Env}
open Dialogue (Condition wordAt)
open Dialogue.Scheduled (summarize? terminal)
open TaskGroup.Lane (worked workArgs scalar)
variable {id_ w : UInt64}
open Dialogue.Scheduled (At Ending Local Exception)
open Interleaving.CallTree (Eval)
variable {cells : Cells}

def loads (key : UInt64) (n : Nat) (last : UInt64) :=
  List.replicate n (Mark.atomic (.load key 0)) ++ [Mark.atomic (.load key last)]

inductive Checks (key : UInt64) : UInt64 → List Mark → Prop
  | ready (nonzero : status n) : Checks key n []
  | observed (set_ : last ≠ 0) : Checks key 0 (loads key k last)

theorem Checks.retry (h : Checks id_ 0 xs) : Checks id_ 0 (.atomic (.load id_ 0)::xs) := by
  cases h with
  | ready nonzero => cases nonzero
  | @observed last n set_ => exact .observed (k := n+1) set_

theorem Poll.ran {w : UInt64} (s : Poll p q) (abi : Publication p d) (actual : visit d p policy q (pollArgs id_ w) log tag slots) :
    Checks id_ w log ∧ tag = status w ∧ Prefix (final_ id_ w s.hit s.miss) slots := by
  have task := s.round (id_ := id_) (w := w) (policy := policy) abi
  rw [←s.same] at task
  obtain ⟨xs,ys,b,stage,rfl,round_,continue_⟩ := s.plan.follows (e := start id_ w policy) task actual
  cases round_ with
  | ready nonzero =>
    have ret : return_ d policy true (final_ id_ w s.hit s.miss) ys tag slots := by
      simpa [ending,final_,nonzero] using continue_
    obtain ⟨rfl,rfl,matched⟩ := ret
    exact ⟨.ready nonzero,nonzero.symm,matched⟩
  | error fi set_ =>
    subst w
    obtain ⟨rfl,rfl,matched⟩ := continue_
    exact ⟨.observed (k := 0) set_,rfl,matched⟩
  | loop fi =>
    subst w
    have path : visit d p policy q (pollArgs id_ 0) ys tag slots := continue_
    obtain ⟨seen,result,matched⟩ := Poll.ran s abi path
    exact ⟨seen.retry,result,matched⟩
termination_by log.length
decreasing_by simp_all

end Vive.Core.Reference.Library.TaskPair.Cooperative
