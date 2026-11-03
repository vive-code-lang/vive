-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Select
import Vive.Core.Optimize.Loops.Sites
import Vive.Core.Optimize.Patterns
import Vive.Core.Optimize.Versions
import Vive.Core.Optimize.CounterCycles
import Vive.Core.Optimize.CountedAccess
import Vive.Core.Optimize.BoundedCopy
import Vive.Core.Optimize.StructuredLoop.Plan
import Vive.Core.StripLoop
import Vive.Core.Parallel.Site

namespace Vive.Core.Loops

/-- Concrete operands and checked evidence consumed when an offer wins.
    Indexed-access recipes refer to the same word-range certificate as their
    procedure. -/
structure Recipes (p : CheckedProc) (stored : StoredWord.Plan p) where
  patterns : Optimizer.Patterns p
  versions : List (Optimizer.Version p)
  cycles : CounterCycles.Analysis p
  counted : List (CountedAccess.Loop p stored)
  strips : List (StripLoop.Loop p)
  boundedCopies : List (BoundedCopy.Site p)
  structuredLoops : List (StructuredLoop.Loop p)

def Recipes.plan (p : CheckedProc) (info : Info p) (inputs : InputPlan)
    (base : Array Bool) (stored : StoredWord.Plan p) (low : List Nat) : Recipes p stored :=
  let sites := info.cyclicPCs
  { patterns := Optimizer.Patterns.analyze p sites
    versions := Optimizer.loopVersions p info inputs base
    cycles := CounterCycles.analyze p sites
    counted := CountedAccess.select p stored info
    strips := StripLoop.select p low info
    boundedCopies := sites.toList.filterMap fun head =>
      (BoundedCopy.find? p head).map fun body => ⟨head,body⟩
    structuredLoops := if Parallel.hasGate p then [] else StructuredLoop.select p info }

/-- Cost the source work avoided over an eight-iteration comparison window.
    Setup and emitted copies are accounted for separately. ABI-specific exits
    and target restrictions are supplied at final selection. -/
def Recipes.alternatives (recipes : Recipes p stored) (info : Info p) : Array Offer := Id.run do
  let make := fun (pc : Nat) (kind : Kind) (targets : List Target) (work setup : Nat) (growth : Int) =>
    ({entry := pc, kind, members := info.membersAt pc, targets, cost := ⟨8*work,setup,growth⟩} : Offer)
  let c : List Target := [.c]
  let rust : List Target := [.rust]
  let mut offers := #[]
  for row in recipes.structuredLoops do
    if row.limit matches .lit _ then
      offers := offers.push (make row.head .structured c 1 0 0)
  for row in recipes.counted do
    let reads := row.fields.length + (row.rows.map (·.reads.length)).getD 0
    offers := offers.push (make row.head .counted c (reads+1) reads (row.body.length : Int))
  for row in recipes.strips do
    offers := offers.push (make row.header .strip c (row.body.length+1) row.views.length (row.body.length : Int))
  for (row,index) in recipes.versions.zipIdx do
    let elided := row.region.pcs.countP row.unchecked
    let tests := match row.guard with | .iteration g => g.owners.length+1 | .entry _ => 2
    offers := offers.push { make row.header .version c elided tests (row.region.pcs.size : Int) with
      members := row.region.pcs.push row.header, index }
  for row in recipes.boundedCopies do
    offers := offers.push (make row.head .copy c 6 4 4)
  let pat := recipes.patterns
  for ⟨pc,row⟩ in pat.loops.toList do
    let kind := match row with
      | .repeatStore _ => Kind.repeatStore
      | .countShifts _ => .countShifts
      | .moveBytes _ => .move
    offers := offers.push (make pc kind c 4 2 2)
  for (pc,_) in pat.byteRuns do offers := offers.push (make pc .byteRun c 3 2 4)
  for pc in pat.equalFields.keys do offers := offers.push (make pc .equalFields rust 4 2 2)
  for (pc,_) in pat.tableScans do offers := offers.push (make pc .tableScan rust 3 2 3)
  for (pc,_) in pat.predicates do offers := offers.push (make pc .predicate rust 3 2 4)
  for (pc,_) in pat.strides do offers := offers.push (make pc .stridePair rust 4 3 5)
  unless recipes.cycles.isEmpty do
    for pc in [:p.code.size] do
      if let .step op yes no := p.code[pc]! then
        if (recipes.cycles.rewrite? pc op yes no).isSome then
          offers := offers.push ⟨pc,.counterCycle,#[pc],[.c,.rust],⟨16,0,-1⟩,0⟩
  return offers

end Vive.Core.Loops
