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

/-- Price the memory operations, control transfers and cloned sites changed
    by each recipe. Unchanged scalar operations cancel from the comparison. -/
def Recipes.alternatives (recipes : Recipes p stored) (info : Info p) : Array Offer := Id.run do
  let make := fun (pc : Nat) (kind : Kind) (targets : List Target) (cost : Cost) =>
    ({entry := pc, kind, members := info.membersAt pc, targets, cost} : Offer)
  let c : List Target := [.c]
  let rust : List Target := [.rust]
  let mut offers := #[]
  for row in recipes.structuredLoops do
    if let .lit n := row.limit then
      offers := offers.push (make row.head .structured c {scalar := {branches := 1}, trips := some n.toNat})
  for row in recipes.counted do
    let reads := row.fields.length + (row.rows.map (·.reads.length)).getD 0
    offers := offers.push (make row.head .counted c
      {scalar := {branches := reads+1}, entry := {branches := reads}, addedInstructions := row.body.length})
  for row in recipes.strips do
    offers := offers.push (make row.header .strip c
      {scalar := {arithmetic := row.body.length, branches := row.views.length+1}
       grouped := {arithmetic := row.body.length}, lanes := 2
       entry := {branches := row.views.length}, addedInstructions := row.body.length})
  for (row,index) in recipes.versions.zipIdx do
    let elided := row.region.pcs.countP row.unchecked
    let tests := match row.guard with | .iteration g => g.owners.length+1 | .entry _ => 2
    let cost : Cost := {scalar := {branches := elided}, entry := {branches := tests}, addedInstructions := row.region.pcs.size}
    offers := offers.push {make row.header .version c cost with members := row.region.pcs.push row.header, index}
  for row in recipes.boundedCopies do
    offers := offers.push (make row.head .copy c
      {scalar := {loads := 1, stores := 1, branches := 2}, grouped := {loads := 1, stores := 1}
       entry := {branches := 2, calls := 1}, lanes := 8, addedInstructions := 3})
  for ⟨pc,row⟩ in recipes.patterns.loops.toList do
    let (kind,cost) : Kind × Cost := match row with
      | .repeatStore _ => (.repeatStore, {scalar := {stores := 1, branches := 1}, grouped := {stores := 1}, lanes := 8})
      | .countShifts _ => (.countShifts, {scalar := {arithmetic := 2, branches := 1}, entry := {arithmetic := 1}})
      | .moveBytes _ => (.move, {scalar := {loads := 1, stores := 1, branches := 1}, entry := {calls := 1}})
    offers := offers.push (make pc kind c cost)
  let scan := fun pc kind targets =>
    make pc kind targets {scalar := {loads := 1, branches := 2}, grouped := {loads := 1, branches := 1},
                          lanes := 8, entry := {branches := 1}, addedInstructions := 2}
  for (pc,_) in recipes.patterns.byteRuns do offers := offers.push (scan pc .byteRun c)
  for pc in recipes.patterns.equalFields.keys do
    offers := offers.push (make pc .equalFields [.c,.rust]
      {scalar := Work.region p (info.membersAt pc), grouped := {loads := 2, arithmetic := 1, branches := 1}
       entry := {branches := 3}, lanes := 8, addedInstructions := 5})
  for (pc,_) in recipes.patterns.tableScans do offers := offers.push (scan pc .tableScan rust)
  for (pc,s) in recipes.patterns.predicates do
    let width := match s.predicate with
      | .atom ⟨.eq,_,_,false⟩ => 16
      | _ => if s.predicate.isAscii then 8 else 1
    offers := offers.push (make pc .predicate [.c,.rust]
      {scalar := Work.region p (info.membersAt pc), grouped := {loads := 1, arithmetic := s.predicate.bounds.length, branches := 1}
       entry := {branches := 2}, lanes := width, addedInstructions := 4})
  for (pc,_) in recipes.patterns.strides do offers := offers.push (scan pc .stridePair rust)
  unless recipes.cycles.isEmpty do
    for pc in [:p.code.size] do
      if let .step op yes no := p.code[pc]! then
        if (recipes.cycles.rewrite? pc op yes no).isSome then
          offers := offers.push ⟨pc,.counterCycle,#[pc],[.c,.rust],
            {scalar := {arithmetic := 1}, addedInstructions := -1},0⟩
  return offers

end Vive.Core.Loops
