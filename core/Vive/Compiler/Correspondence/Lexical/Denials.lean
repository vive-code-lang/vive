-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Eval

namespace Vive.Compiler.Correspondence.Lexical
open Core Reference

/-- Worker observations whose launch is unconditionally denied in
    a replay of a particular host admission pattern. -/
abbrev Denials := List (String × String)

def denyOp : Op := .cmp .eq (.lit 0) (.lit 1)

def Denials.gate (ds : Denials) (scope name : String) :=
  if (scope,name) ∈ ds then denyOp else .joinStart

def Denials.allow (ds : Denials) (policy : RunPolicy) (scope name : String) :=
  if (scope,name) ∈ ds then false else policy.admitParallel

@[simp] theorem Denials.none (policy : RunPolicy) (g n : String) :
    Denials.allow [] policy g n = policy.admitParallel := rfl

theorem Denials.step (ds : Denials) (policy : RunPolicy) (g n : String) :
    runOp policy slots mem (ds.gate g n) = .ok ⟨ds.allow policy g n,slots,mem⟩ := by
  unfold gate allow
  split <;> rfl

end Vive.Compiler.Correspondence.Lexical
