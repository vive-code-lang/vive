-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.RepeatedStores
import Vive.Core.Optimize.ShiftRuns
import Vive.Core.Optimize.BoundedCopy
import Vive.Core.Optimize.ByteMoveRuns
import Vive.Core.Optimize.ExchangeRuns
import Vive.Core.Optimize.BytePredicateRun
import Vive.Core.Optimize.BytePredicates
import Vive.Core.Optimize.PackedPredicate
import Vive.Core.Optimize.EqualFields
import Vive.Core.Optimize.TableScans

namespace Vive.Core.Optimizer

/-- Mutually exclusive rewrites selected at a store or loop test. -/
inductive LoopRewrite (p : CheckedProc) (pc : Nat) where
  | repeatStore (loop : RepeatedStores.Loop p pc)
  | countShifts (loop : ShiftRuns.Loop p pc)
  | exchange (loop : ExchangeRuns.Loop p pc)
  | moveBytes (loop : ByteMoveRuns.Loop p pc)

/-- Three lowerings of a matching byte prefix. The masked path enters at the
    accepting latch; the other two start at the bounded read. -/
inductive PrefixScan (p : CheckedProc) where
  | packed (plan : PackedPredicate.Plan)
  | masked (plan : BytePredicateRun.Plan)
  | predicate (plan : BytePredicates.Plan)
  | literal (plan : TableScans.Comparison p)
  | equalFields {head : Nat} (plan : EqualFields.Prefix p head)

/-- Each match belongs to the exact checked procedure and, for local rewrites,
    the original instruction address certified by its recognizer. -/
structure Patterns (p : CheckedProc) where
  copies : Array (BoundedCopy.Site p) := #[]
  loops : Std.DHashMap Nat (LoopRewrite p) := {}
  equalFields : Std.DHashMap Nat (EqualFields.Prefix p) := {}
  packedRuns : Std.HashMap Nat PackedPredicate.Plan := {}
  byteRuns : Std.HashMap Nat BytePredicateRun.Plan := {}
  predicates : Std.HashMap Nat BytePredicates.Plan := {}

def Patterns.analyze (p : CheckedProc) (sites : Array Nat) : Patterns p := Id.run do
  if sites.isEmpty then return {}
  let mut patterns : Patterns p := {}
  for pc in sites do
    let ins := p.code[pc]!
    match ins with
    | .step (.byteStore _ (.reg _) _ _) .. =>
      if let some loop := RepeatedStores.find? p pc then
        patterns := {patterns with loops := patterns.loops.insert pc (.repeatStore loop)}
    | .step (.cmp .lt (.reg _) _) yes _ | .step (.cmp .eq (.reg _) _) _ yes =>
      if ins matches .step (.cmp .lt ..) .. then
        if let some packed := PackedPredicate.plan? p pc then
          patterns := {patterns with packedRuns := patterns.packedRuns.insert pc packed}
        if let some exchange := ExchangeRuns.find? p pc then
          patterns := {patterns with loops := patterns.loops.insert pc (.exchange exchange)}
        if let some copy := BoundedCopy.find? p pc then
          patterns := {patterns with copies := patterns.copies.push ⟨pc,copy⟩}
      if let some scan := EqualFields.prefix? p pc yes then
        patterns := {patterns with equalFields := patterns.equalFields.insert pc scan}
      if let some scan := ByteScan.Source.read? p pc then
        if let some predicate := BytePredicates.plan? p scan then
          patterns := {patterns with predicates := patterns.predicates.insert pc predicate}
        if let some run := BytePredicateRun.plan? p scan then
          unless patterns.byteRuns.contains run.latch do
            patterns := {patterns with byteRuns := patterns.byteRuns.insert run.latch run}
      if ins matches .step (.cmp .eq _ (.lit 0)) .. then
        if let some shift := ShiftRuns.find? p pc then
          patterns := {patterns with loops := patterns.loops.insert pc (.countShifts shift)}
        else if let some move := ByteMoveRuns.find? p pc then
          patterns := {patterns with loops := patterns.loops.insert pc (.moveBytes move)}
    | _ => pure ()
  return patterns

end Vive.Core.Optimizer
