-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Shape
import Vive.Core.Reference.Interleaving.History

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

open Scheduler (Activation World Task)

/-- Framing the worker at one instruction keeps its grants, callers
    and private banks. -/
def position (a : Activation) (pc : Nat) (slots : Slots) :=
  {a with frame := {a.frame with pc,slots}}

inductive Compute : Op → Prop where
  | length : Compute (.len i j)
  | cmp : Compute (.cmp fn x y)
  | bin : Compute (.bin fn i x y)
  | set : Compute (.set i x)

theorem Compute.active (local_ : Compute op) (at_ : a.frame.proc.code[a.frame.pc]? = some (.step op yes no))
    (run : runOp policy a.frame.slots w.memory op = .ok ⟨ok,s,w.memory⟩) :
    Scheduler.active p cfg policy a w = .ok (.active (position a (if ok then yes else no) s),w) := by
  have hit : a.frame.proc.code[a.frame.pc]! = .step op yes no := by
    simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_]
  cases local_ <;> simp [Scheduler.active,Scheduler.advanceFrame,Machine.advance,at_,hit,run,
    bind,Except.bind,pure,Except.pure,position]

theorem measure_step (body : Certificate a.frame.proc target forward rest.size) :
    Scheduler.active p cfg policy (position a 0 (begin_ parent pivot rest)) w =
      .ok (.active (position a 1 (measured parent pivot rest)),w) := by
  apply Compute.active (s := measured parent pivot rest) (ok := true) .length (body.site 0)
  simp [begin_,measured,-Array.set!_eq_setIfInBounds,runOp,position,read_length,bind,Except.bind,pure,Except.pure]

theorem compare_step (body : Certificate a.frame.proc target forward rest.size)
    (bounds : parent.length < UInt64.size) (fits : pivot < UInt64.size) :
    Scheduler.active p cfg policy (position a 1 (measured parent pivot.toUInt64 rest)) w =
      .ok (.active (position a (if pivot ≤ parent.length then 2 else 5) (measured parent pivot.toUInt64 rest)),w) := by
  have step := Compute.active (p := p) (cfg := cfg) (policy := policy) (w := w)
    (a := position a 1 (measured parent pivot.toUInt64 rest)) (ok := decide (pivot ≤ parent.length))
    (s := measured parent pivot.toUInt64 rest) .cmp (body.site 1)
    (by simp [runOp,position,Library.cmp_le fits bounds,bind,Except.bind,pure,Except.pure])
  simpa [position] using step

theorem subtract_step (body : Certificate a.frame.proc target forward rest.size) :
    Scheduler.active p cfg policy (position a 2 (measured parent pivot rest)) w =
      .ok (.active (position a 3 (splitAt parent pivot rest)),w) := by
  apply Compute.active (s := splitAt parent pivot rest) (ok := true) .bin (body.site 2)
  simp [measured,splitAt,-Array.set!_eq_setIfInBounds,runOp,position,IR.Bin.eval,bind,Except.bind,pure,Except.pure]

/-- When the pivot is in range the real worker reaches its call in
    three steps with the original length and exact tail. -/
theorem preflight (body : Certificate a.frame.proc target forward rest.size)
    (bounds : parent.length < UInt64.size) (valid : pivot ≤ parent.length) :
    Interleaving.Schedule.run p cfg policy (.active (position a 0 (begin_ parent pivot.toUInt64 rest))) w [i,j,k] =
      .ok (.active (position a 3 (splitAt parent pivot.toUInt64 rest)),w) := by
  simp [Interleaving.Schedule.run,Scheduler.step,Scheduler.visit,measure_step body,
    compare_step body bounds (Nat.lt_of_le_of_lt valid bounds),valid,subtract_step body,bind,Except.bind]

/-- An invalid pivot enters the helper's refusal return after the
    length comparison. It has opened zero windows. -/
theorem rejected (body : Certificate a.frame.proc target forward rest.size)
    (fits : pivot < UInt64.size) (invalid : parent.length < pivot) :
    Interleaving.Schedule.run p cfg policy (.active (position a 0 (begin_ parent pivot.toUInt64 rest))) w [i,j] =
      .ok (.active (position a 5 (measured parent pivot.toUInt64 rest)),w) := by
  simp [Interleaving.Schedule.run,Scheduler.step,Scheduler.visit,measure_step body,
    compare_step body (Nat.lt_trans invalid fits) fits,Nat.not_le_of_gt invalid,bind,Except.bind]

end Vive.Compiler.Correspondence.Tasks.Partition
