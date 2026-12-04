-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Syntax
import ViveProofs.Scheduling.Scope.Usage.Solver

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration Vive.Surface.Elaboration.Calls
open Effects.Generation (Relates)
open scoped ViveProofs.Scheduling.Scope.Usage

@[usage_steps] theorem viewArgument_still (s a b) : Still (viewArgument s a b) keep := by
  unfold viewArgument
  preserve

@[usage_steps] theorem checkValue_still (arg required mode) : Still (checkValue arg required mode) keep := by
  unfold checkValue
  preserve

@[usage_steps] theorem slot_still (v ty) : Still (slot @fresh v ty) keep := by
  unfold slot
  preserve

theorem argument_checks (value_ : Checks path value) (place_ : Checks path read_) :
    Checks path (argument arg param mode value read_) := by
  unfold argument
  repeat' first | exact value_ | exact place_ | usage_step

theorem single (args : Array Expr) (h : args.size = 1) : sequence (args.toList.map ofExpr) = ofExpr args[0] := by
  obtain ⟨_ | ⟨a,tail⟩⟩ := args
  · cases h
  cases tail with
  | nil => simp [sequence]
  | cons _ tail => change tail.length+1+1 = 1 at h; omega

end ViveProofs.Scheduling.Scope.Usage
