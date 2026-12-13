-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Basic

/-! Arithmetic facts and field range tests used by an ordered loop variant. -/
namespace Vive.Core.Optimizer.Elision.Stream

inductive FittedKind where
  | high | aboveBase | aboveLap | scaled
  deriving BEq, DecidableEq

/-- Identify the fitted span and the factor applied to an unscaled sum. -/
structure Fitted where
  field : Nat
  unit : Nat
  kind : FittedKind

end Vive.Core.Optimizer.Elision.Stream

namespace Vive.Core.Loops.Arithmetic
open Optimizer.Elision.Stream (Fitted)

def wordMax := UInt64.size - 1

structure Plan where
  tests : Std.HashSet Nat := {}
  maxLaps : Nat := wordMax
  facts : Std.HashMap Nat Fitted := {}
  deriving Inhabited

def Plan.bounded (a : Plan) : Bool := a.maxLaps < wordMax

def Plan.highZero (a : Plan) (pc : Nat) : Bool :=
  a.facts[pc]?.any (·.kind == .high)

def Plan.taken (a : Plan) (pc : Nat) : Bool :=
  a.tests.contains pc || a.facts[pc]?.any (·.kind != .high)

end Vive.Core.Loops.Arithmetic

namespace Vive.Core.Loops.FieldRanges

structure Probe where
  pc : Nat
  root : Nat
  high : UInt64
  fields : Std.HashSet Nat := {}
  deriving Inhabited

structure Plan where
  inputs : List Nat := []
  high : UInt64 := 0
  probes : Std.HashMap Nat Probe := {}
  cost : Nat := 0
  deriving Inhabited

end Vive.Core.Loops.FieldRanges
