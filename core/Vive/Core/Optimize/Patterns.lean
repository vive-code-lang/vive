-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IdentityMap.Plan
import Vive.Core.PackedLane
import Vive.Core.Optimize.IndexedFill
import Vive.Core.Optimize.RepeatedStores
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.Optimize.BytePredicateRun
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.EqualFields
import Vive.Core.Optimize.GuardedStrides
import Vive.Core.Optimize.TableScans
import Vive.Core.Optimize.RecordValidation
import Vive.Core.Optimize.ReadWindows

namespace Vive.Core.Optimizer

structure MapLoop where
  head : Nat
  spec : MapSpec
  body : IdentityMap.Body

structure IdentityLoop extends MapLoop where
  action : IdentityMap.Action

/-- Mutually exclusive rewrites selected at a store or zero-test instruction. -/
inductive LoopRewrite (p : CheckedProc) (pc : Nat) where
  | repeatStore (loop : RepeatedStores.Loop p pc)
  | countShifts (loop : ShiftRuns.Loop p pc)
  | moveBytes (loop : ByteMoveRuns.Loop p pc)

/-- Each match belongs to the exact checked procedure and, for local rewrites,
    the original instruction address certified by its recognizer. -/
structure Patterns (p : CheckedProc) where
  identity : Option IdentityLoop := none
  packed : Option MapLoop := none
  fills : Std.DHashMap Nat (IndexedFill.Loop p) := {}
  loops : Std.DHashMap Nat (LoopRewrite p) := {}
  equalFields : Std.DHashMap Nat (EqualFields.Plan p) := {}
  byteRuns : Std.HashMap Nat BytePredicateRun.Plan := {}
  tableScans : Std.HashMap Nat TableScans.Plan := {}
  strides : Std.HashMap Nat GuardedStrides.Pair := {}
  predicates : Std.HashMap Nat BytePredicates.Plan := {}

def Patterns.analyze (graph : Checked) (p : CheckedProc) : Patterns p := Id.run do
  let mut patterns : Patterns p := {
    identity := (IdentityMap.analyze graph p).map fun s => ⟨⟨s.head,s.spec,s.body⟩,s.action⟩
    packed := (PackedLane.analyze graph p).map fun s => ⟨s.head,s.spec,s.body⟩
    strides := GuardedStrides.pairs p
    predicates := BytePredicates.plans p }
  for h : pc in [:p.code.size] do
    let ins := p.code[pc]
    match ins with
    | .step (.byteStore _ (.reg _) _ _) .. =>
      if let some loop := RepeatedStores.find? p pc then
        patterns := {patterns with loops := patterns.loops.insert pc (.repeatStore loop)}
    | .step (.cmp .lt (.reg _) _) yes _ | .step (.cmp .eq (.reg _) _) _ yes =>
      if let some loop := IndexedFill.find? p pc then
        patterns := {patterns with fills := patterns.fills.insert pc loop}
      if let some scan := EqualFields.find? p pc yes then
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
  writebacks : List Nat
  results : Bool → List Nat

def FrameOutputs.windows (o : FrameOutputs) (p : CheckedProc) := ReadWindows.select p o.writebacks
def FrameOutputs.records (o : FrameOutputs) (p : CheckedProc) := RecordValidation.plans p o.results

end Vive.Core.Optimizer
