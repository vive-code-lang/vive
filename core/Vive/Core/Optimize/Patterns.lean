-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.RepeatedStores
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.Optimize.BytePredicateRun
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.EqualFields
import Vive.Core.Optimize.GuardedStrides
import Vive.Core.Optimize.TableScans

namespace Vive.Core.Optimizer

/-- Mutually exclusive rewrites selected at a store or zero-test instruction. -/
inductive LoopRewrite (p : CheckedProc) (pc : Nat) where
  | repeatStore (loop : RepeatedStores.Loop p pc)
  | countShifts (loop : ShiftRuns.Loop p pc)
  | moveBytes (loop : ByteMoveRuns.Loop p pc)

/-- Each match belongs to the exact checked procedure and, for local rewrites,
    the original instruction address certified by its recognizer. -/
structure Patterns (p : CheckedProc) where
  loops : Std.DHashMap Nat (LoopRewrite p) := {}
  equalFields : Std.DHashMap Nat (EqualFields.Prefix p) := {}
  byteRuns : Std.HashMap Nat BytePredicateRun.Plan := {}
  tableScans : Std.HashMap Nat TableScans.Plan := {}
  strides : Std.HashMap Nat GuardedStrides.Pair := {}
  predicates : Std.HashMap Nat BytePredicates.Plan := {}

def Patterns.analyze (p : CheckedProc) (sites : Array Nat) : Patterns p := Id.run do
  if sites.isEmpty then return {}
  let mut patterns : Patterns p := {
    strides := GuardedStrides.pairs p sites
    predicates := BytePredicates.plans p sites }
  for pc in sites do
    let ins := p.code[pc]!
    match ins with
    | .step (.byteStore _ (.reg _) _ _) .. =>
      if let some loop := RepeatedStores.find? p pc then
        patterns := {patterns with loops := patterns.loops.insert pc (.repeatStore loop)}
    | .step (.cmp .lt (.reg _) _) yes _ | .step (.cmp .eq (.reg _) _) _ yes =>
      if let some scan := EqualFields.prefix? p pc yes then
        patterns := {patterns with equalFields := patterns.equalFields.insert pc scan}
      if let some scan := TableScans.find? p pc then
        patterns := {patterns with tableScans := patterns.tableScans.insert pc scan}
      if let some run := BytePredicateRun.find? p pc then
        unless patterns.byteRuns.contains run.latch do
          patterns := {patterns with byteRuns := patterns.byteRuns.insert run.latch run}
      if ins matches .step (.cmp .eq _ (.lit 0)) .. then
        if let some shift := ShiftRuns.find? p pc then
          patterns := {patterns with loops := patterns.loops.insert pc (.countShifts shift)}
        else if let some move := ByteMoveRuns.find? p pc then
          patterns := {patterns with loops := patterns.loops.insert pc (.moveBytes move)}
    | _ => pure ()
  return patterns

/-- Frame lowering supplies the registers visible to the caller on each exit. -/
structure FrameOutputs where
  results : Bool → List Nat

end Vive.Core.Optimizer
