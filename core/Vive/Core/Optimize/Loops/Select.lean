-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Selection
import Vive.Core.Optimize.Loops.Pricing

namespace Vive.Core.Loops

private structure Score where
  primary : Int := 0
  secondary : Int := 0
  deriving Inhabited

private def Score.plus (a b : Score) : Score :=
  ⟨a.primary + b.primary, a.secondary + b.secondary⟩

private def Score.better (a b : Score) : Bool :=
  a.primary > b.primary || (a.primary == b.primary && a.secondary > b.secondary)

private def Quote.rank (q : Quote) (goal : Goal) (o : Offer p stored) : Score :=
  match goal with
  | .speed => ⟨q.score, -(q.growthBytes + q.setup + q.recovery)⟩
  | .size =>
    -- Share simple byte preflights between profiles. Charge the full
    -- growth against the budget and prefer any smaller implementation.
    let shared : Bool := match o.implementation with
      | .ordered plan@(.counted _ #[c]) =>
        let input := match c.trip.limit with | .reg k => (p.decl.args[k]?).any (·.live) | _ => false
        input && c.guards.isEmpty && (plan.byteTest || plan.byteFill?.isSome)
      | _ => false
    ⟨if shared then 0 else -q.growthBytes, q.score⟩

private structure Interval where
  offer : Nat
  start : Nat
  stop : Nat
  bytes : Nat
  score : Score
  deriving Inhabited

private def predecessor (rows : Array Interval) (i start : Nat) : Nat := Id.run do
  let mut low := 0
  let mut high := i
  while low < high do
    let middle := (low + high) / 2
    if rows[middle]!.stop ≤ start then low := middle + 1 else high := middle
  return low

private structure Alternative where
  bytes : Nat := 0
  score : Score := {}
  chosen : List Nat := []
  deriving Inhabited

@[inline] private def Alternative.take (a : Alternative) (row : Interval) (score := a.score.plus row.score) : Alternative :=
  ⟨a.bytes+row.bytes,score,row.offer :: a.chosen⟩

/-- Retain only improving scores in increasing size order. The bounded
    frontier is used only if the ordinary weighted solution exceeds budget. -/
private def pareto (alternatives : Array Alternative) (budget limit : Nat) : Array Alternative := Id.run do
  let sorted := alternatives.qsort fun a b => a.bytes < b.bytes ||
    (a.bytes == b.bytes && a.score.better b.score)
  let mut out := #[]
  for a in sorted do
    if out.back?.all (fun (b : Alternative) => a.score.better b.score) then out := out.push a
  if out.size ≤ limit then return out
  let bin := (budget+limit-1)/limit
  let mut bounded := #[out[0]!]
  for a in out do
    if a.bytes == 0 then continue
    if bounded.back!.bytes != 0 && (bounded.back!.bytes-1)/bin == (a.bytes-1)/bin then
      bounded := bounded.set! (bounded.size-1) a
    else bounded := bounded.push a
  return bounded

private def withinBudget (rows : Array Interval) (budget : Nat) : List Nat := Id.run do
  let mut frontiers : Array (Array Alternative) := #[#[{}]]
  for h : i in [:rows.size] do
    let row := rows[i]
    let mut alternatives := frontiers[i]!
    for previous in frontiers[predecessor rows i row.start]! do
      if previous.bytes + row.bytes ≤ budget then
        alternatives := alternatives.push (previous.take row)
    frontiers := frontiers.push (pareto alternatives budget 32)
  return frontiers.back!.back!.chosen

/-- Size and speed share the same physical work, observations and budget. -/
structure Selector (p : CheckedProc) (stored : StoredWord.Plan p) where
  private rank : Array Nat
  private offers : Array (Offer p stored)
  private quotes : Array Quote
  private budget : Nat
  private includeData : Bool

def Selector.prepare (rank : Array Nat) (offers : Array (Offer p stored))
    (policy : Policy := {}) (source : Nat := rank.size) : Selector p stored :=
  let prices := policy.prices
  let histories := policy.histories
  -- The default budget covers instruction growth in the body and expanded
  -- helpers. An explicit deployment budget also covers immutable data.
  let budget := policy.growthBytes.getD (prices.instructionBytes *
    offers.foldl (fun n o => max n (max (o.cost.scalar.units prices) (source + o.cost.expandedInstructions))) source)
  let quotes := offers.map fun o =>
    let known := if histories.isEmpty then none else
      histories[(o.entry,o.kind,o.profileIndex,some o.cost.lanes)]? <|> histories[(o.entry,o.kind,o.profileIndex,(none : Option Nat))]?
    match known with
    | some h => o.cost.quoteHistory prices h
    | none => o.cost.quote prices
  ⟨rank,offers,quotes,budget,policy.growthBytes.isSome⟩

/-- Weighted interval selection compares a whole-region recipe with the sum of its
    best disjoint children. A tied score retains the earlier selection. -/
def Selector.choose (s : Selector p stored) (goal : Goal)
    (available : Offer p stored → Bool := fun _ => true) : Selection p stored := Id.run do
  let ⟨rank,offers,quotes,budget,includeData⟩ := s
  if offers.isEmpty then return {}
  let mut reasons := Array.replicate offers.size Disposition.overlap
  let mut rows := #[]
  for h : i in [:offers.size] do
    let o := offers[i]
    let quote := quotes[i]!
    let growth := if includeData then quote.growthBytes else quote.growthBytes - o.cost.constantBytes
    let score := quote.rank goal o
    if !available o then reasons := reasons.set! i .unavailable
    else if !score.better {} then reasons := reasons.set! i .cost
    else if growth > (budget : Int) then reasons := reasons.set! i .budget
    else
      let atEntry := rank[o.entry]!
      let (first,last) := o.members.foldl (fun (a,b) pc =>
        let pos := rank[pc]!
        (min a pos, max b pos)) (atEntry,atEntry)
      rows := rows.push (⟨i,first,last+1,growth.toNat,score⟩ : Interval)
  rows := rows.qsort fun a b => a.stop < b.stop || (a.stop == b.stop && a.offer < b.offer)
  let mut best : Array Alternative := #[{}]
  for h : i in [:rows.size] do
    let row := rows[i]
    let prior := best[predecessor rows i row.start]!
    let score := prior.score.plus row.score
    let skip := best[i]!
    best := best.push (if score.better skip.score then prior.take row score else skip)
  let winner := best.back!
  let ids := (if winner.bytes ≤ budget then winner.chosen else withinBudget rows budget).reverse
  let mut chosen := #[]
  let mut entries := {}
  let mut coverage : Std.HashMap Nat Nat := {}
  for id in ids do
    let o := offers[id]!
    reasons := reasons.set! id .selected
    chosen := chosen.push o
    entries := entries.insert o.entry id
    coverage := o.members.foldl (fun s pc => s.insert pc o.entry) (coverage.insert o.entry o.entry)
  return ⟨offers,quotes,chosen,reasons,ids,entries,coverage⟩

end Vive.Core.Loops
