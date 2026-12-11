-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Domain
import Vive.Core.Optimize.Loops.Iteration
import Vive.Core.Optimize.Loops.Lanes.Separation
import Vive.Core.Optimize.Loops.Lanes.Render

/-! A backend describes each offer independently of region analysis and JSON rendering. -/
namespace Vive.Core.Loops.Report

def argName (slot : Nat → String) : Arg → String
  | .reg i => slot i
  | .lit n => toString n

def ssaArgName (slot : Nat → String) : Arg → String :=
  argName (fun i => "%" ++ slot i)

/-- The chosen profile decides whether a proof may rely on admitted loans. -/
structure LaneOutput where
  stores : Lanes.Stores
  samplePeriod : Option Nat
  compactionWidth : Option Nat
  rules : List (Lanes.Span × Lanes.SeparationRule)

def LaneOutput.ofPlan (v : Lanes.Plan p) (admitted : Bool) : List LaneOutput :=
  v.body.stores.toList.zipIdx.map fun (stores,i) =>
    ⟨stores, v.samplePeriod?, v.compactionWidth?, v.separationRules admitted i⟩

def laneWindow (slot : Nat → String) (s : Lanes.Span) (width := s.layout.bytes)
    (arg := ssaArgName slot) :=
  s!"{slot s.view}[{s.indexExpr arg (some "lane")}, {width} byte(s)]"

def LaneOutput.guards (o : LaneOutput) (slot : Nat → String) : List String :=
  let w := o.stores.window
  o.rules.filterMap fun (src,rule) => do
    let requirement ← match rule with
      | .disjointPrefix => some "disjoint byte envelopes across the fitted prefix"
      | .identicalOrDisjointPrefix => some "identical or disjoint windows across the fitted prefix"
      | .disjointGroup => some "disjoint byte envelopes per group"
      | .identicalOrDisjointGroup => some "identical or disjoint windows per group"
      | .planePrefix cap => some s!"at most {cap} iterations across the fitted prefix"
      | .disjointViews | .admittedLoans | .sameLane | .forwardOnly | .disjointPlanes _ => none
    return s!"parallel execution requires {requirement} for {laneWindow slot src src.layout.bytes} and {laneWindow slot w.first w.width}"

structure Recipe where
  label : String
  guards : Option (List String) := none
  dimensions : Array Affine.Dimension := #[]
  preflight : Option (Nat × Array Span) := none
  tiling : Option Nat := none
  shuffleTile : Bool := false
  laneOutputs : List LaneOutput := []

end Vive.Core.Loops.Report
