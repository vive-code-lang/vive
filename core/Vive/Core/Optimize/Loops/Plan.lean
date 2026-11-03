-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Recipes
import Vive.Core.Optimize.Loops.Ordered
import Vive.Core.Optimize.Loops.Lanes
import Vive.Core.Optimize.Loops.Affine
import Vive.Core.Optimize.Loops.Storage
import Vive.Core.Optimize.Loops.EntrySpan

namespace Vive.Core.Loops

/-- All candidate payloads refer to this one final checked procedure. The
    original graph provides the fallback for every version and every target. -/
structure Plans (p : CheckedProc) (stored : StoredWord.Plan p) extends Recipes p stored where
  info : Info p
  facts : Array (Facts p)
  entryBounds : Std.HashSet Nat
  storage : Storage.Plan p
  ordered : Array (Ordered.Plan p)
  sharedSpans : Array Ordered.Counted
  lanes : Array (Lanes.Plan p)
  affine : Array (Affine.Plan p)
  offers : Array Offer
  affineAssessments : Thunk (Array Affine.Assessment)

private def knownLaps (f : Facts p) : Option Nat := do
  let trip ← f.trip
  let .lit limit := trip.limit | none
  let rec ← f.recurrences.find? (·.home == trip.counter)
  let (_, .literal first) ← rec.initial.head? | none
  guard (rec.initial.all fun (_,v) => v == .literal first)
  trip.count? first.toNat limit.toNat

private def countedSetup (c : Ordered.Counted) :=
  6 + 4 * c.spans.size + c.guards.length + c.motion.items.size

private def orderedOffer (plan : Ordered.Plan p) (index laps : Nat) (proved : Nat → Bool) : Offer :=
  let r := plan.region
  let (targets,cost) := match plan with
    | .elements _ m =>
      let work := m.input.bytes + m.output.bytes + (if m.identity || m.zeroIdentity then 8 else 3)
      ([Target.c], ⟨laps*work,4,r.members.size⟩)
    | .counted _ variants =>
      -- A unit counter already controls the original loop. Charge the trip
      -- guard and both span endpoints, and credit only checks that still exist.
      let work := variants.foldl (fun n v =>
        let elided := v.spans.countP fun s => !proved s.pc
        let counter := if v.trip.step.natAbs == 1 then 0 else 1
        let bulk := if v.bulk.isSome then r.members.size else 0
        max n (elided + counter + bulk + v.motion.items.size)) 0
      let setup := variants.foldl (fun n v => max n (countedSetup v)) 0
      let targets := if variants.any (·.bulk.isSome) then [Target.c] else [.c,.rust]
      (targets, ⟨laps*work,setup,r.members.size*variants.size⟩)
    | .motion _ m =>
      let work := m.items.foldl (fun n item => n + match item.init with
        | .binary .mul .. | .linear .. => 2
        | _ => 1) 0
      ([Target.c,.rust], ⟨laps*work,m.items.size,r.members.size + m.items.size⟩)
  ⟨r.header,.ordered,r.members,targets,cost,index⟩

private def lanesOffer (plan : Lanes.Plan p) (r : Region) (index laps : Nat) : Offer :=
  let targets := if plan.supportsRust then [.c,.rust] else [.c]
  let work := plan.body.terms.size + plan.body.reads.size + plan.body.tests.size +
    plan.cursors.size + plan.reductions.size
  ⟨r.header,.lanes,r.members,targets,⟨laps*work,plan.spans.length+2,r.members.size+work⟩,index⟩

private def affineOffer (plan : Affine.Plan p) (index : Nat) : Offer :=
  let targets := if plan.supportsRust then [.c,.rust] else [.c]
  let work := plan.stages.foldl (fun n stage => n + stage.accesses.size) 0
  let rows := min 64 (plan.caps.rows.getD 8)
  let columns := min 64 (plan.caps.columns.getD 8)
  let saved := match plan.kind with
    | .strip => rows*columns*(work+1)
    | .fusion => columns*(work+2)
    | .tile | .interchange => rows*columns*work
  ⟨plan.entry,.affine,plan.members,targets,
    ⟨saved,plan.disjoint.length+plan.constants.length+4,plan.members.size⟩,index⟩

structure Analysis (p : CheckedProc) where
  info : Info p
  definitions : Definitions p
  facts : Array (Facts p)
  ordinary : Array (Thunk (Facts p))
  entryBounds : Std.HashSet Nat
  words : Std.HashMap Nat (List (Nat × UInt64))

/-- Original-path proofs precede versioning and costing. Only the unguarded
    facts may remove a source check outside a selected version. -/
def analyze (p : CheckedProc) (info : Info p) (effects : EffectPlan) (gaps : GapPlan.Plan p)
    (inputWords : Region → List (Nat × UInt64)) (proved : Nat → Bool) : Analysis p := Id.run do
  if info.regions.isEmpty then return ⟨info,{},#[],#[],{},{}⟩
  let defs := Definitions.build p
  let context := Thunk.mk fun _ => EntrySpan.prepare p effects gaps
  let mut facts := #[]
  let mut ordinary := #[]
  let mut entryBounds : Std.HashSet Nat := {}
  let mut words := {}
  for r in info.regions do
    let constants := inputWords r
    unless constants.isEmpty do words := words.insert r.header constants
    let f := defs.facts r constants
    facts := facts.push f
    let source := Thunk.mk fun _ => if f.guards.isEmpty then f else defs.facts r
    ordinary := ordinary.push source
    if f.accesses.any (!proved ·.pc) then
      for pc in EntrySpan.covered context r source.get (fun pc => proved pc || entryBounds.contains pc) do
        entryBounds := entryBounds.insert pc
  return ⟨info,defs,facts,ordinary,entryBounds,words⟩

def plan (graph : Checked) (p : CheckedProc) {stored : StoredWord.Plan p}
    (analysis : Analysis p) (recipes : Recipes p stored)
    (effects : EffectPlan) (storage : Thunk Storage.Prepared)
    (proved : Nat → Bool) : Plans p stored := Id.run do
  let ⟨info,defs,facts,ordinary,entryBounds,words⟩ := analysis
  let inputWords := fun (r : Region) => words.getD r.header []
  let mut ordered := #[]
  let mut sharedSpans := #[]
  let mut lanes := #[]
  let mut offers := recipes.alternatives info
  unless info.regions.isEmpty do
    for r in info.regions, f in facts, source in ordinary do
      let known := knownLaps f
      let laps := min 256 (known.getD 8)
      if let some candidate := Ordered.select graph effects p r f defs source then
        offers := offers.push (orderedOffer candidate ordered.size laps proved)
        if let some span := candidate.sharedSpan? proved then
          let checks := span.spans.size
          -- Both versions test the same unresolved endpoints. A shared
          -- body adds a fit predicate at each access and keeps one call site.
          let cost : Cost := ⟨laps * checks, countedSetup span, 1 + (checks : Int)⟩
          offers := offers.push ⟨r.header,.span,r.members,[.c],cost,sharedSpans.size⟩
          sharedSpans := sharedSpans.push span
        ordered := ordered.push candidate
      if let some candidate := Lanes.plan? effects p r f (inputWords r) then
        let grouped := !candidate.fittedMap && !candidate.fittedReduction
        let work := if grouped && known.any (· < Lanes.groupWidth) then 0 else laps
        offers := offers.push (lanesOffer candidate r lanes.size work)
        lanes := lanes.push candidate
  ordered := Ordered.withBackings p effects ordered
  lanes := Lanes.withBackings p effects lanes
  let affine := if info.regions.isEmpty then #[] else Affine.select graph p info facts effects inputWords
  for h : i in [:affine.size] do offers := offers.push (affineOffer affine[i] i)
  let storagePlan := if !info.regions.isEmpty && p.code.any (fun i => i matches .step (.borrowCell ..) ..)
    then Storage.select storage.get p else {}
  return {
    toRecipes := recipes, info, facts, entryBounds, storage := storagePlan, ordered, sharedSpans, lanes, affine, offers
    affineAssessments := Thunk.mk fun _ => Affine.assess p info facts effects inputWords }

def select (plans : Plans p stored) (target : Target) (goal : Goal)
    (extras : Array Offer := #[]) (available : Offer → Bool := fun _ => true) : Selection :=
  let offers := plans.offers ++ extras
  if offers.isEmpty then {} else choose plans.info.ranks target goal offers available

private def payloadAt? (s : Selection) (pc : Nat) (kind : Kind) (payloads : Array α) : Option α := do
  let o ← s.offerAt? pc
  guard (o.kind == kind)
  payloads[o.index]?

def Plans.orderedAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .ordered plans.ordered

def Plans.sharedSpanAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .span plans.sharedSpans

def Plans.lanesAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .lanes plans.lanes

def Plans.affineAt? (plans : Plans p stored) (s : Selection) (pc : Nat) :=
  payloadAt? s pc .affine plans.affine

end Vive.Core.Loops
