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

private def Quote.rank (q : Quote) (goal : Goal) : Score :=
  match goal with
  | .speed => ⟨q.score, -(q.growthBytes + q.setup + q.recovery)⟩
  | .size => ⟨-q.growthBytes, q.score⟩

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
        alternatives := alternatives.push ⟨previous.bytes+row.bytes,previous.score.plus row.score,row.offer :: previous.chosen⟩
    frontiers := frontiers.push (pareto alternatives budget 32)
  return frontiers.back!.back!.chosen

/-- Weighted interval selection compares a whole-region recipe with the sum of its
    best disjoint children. A tied score retains the earlier selection. -/
def choose (rank : Array Nat) (goal : Goal) (offers : Array (Offer p stored))
    (available : Offer p stored → Bool := fun _ => true) (prices : Prices := {})
    (growthBudget : Option Nat := none) (sourceInstructions : Option Nat := none) (histories : Histories := {}) : Selection p stored := Id.run do
  if offers.isEmpty then return {}
  -- The whole body and any expanded helpers contribute to the original
  -- footprint. A caller with a deployment byte budget can override it.
  let source := sourceInstructions.getD rank.size
  let budget := growthBudget.getD (prices.instructionBytes *
    offers.foldl (fun n o => max n (max (o.cost.scalar.units prices) (source + o.cost.expandedInstructions))) source)
  let mut reasons := Array.replicate offers.size Disposition.overlap
  let mut rows := #[]
  let mut quotes := #[]
  for h : i in [:offers.size] do
    let o := offers[i]
    let known := if histories.isEmpty then none else
      histories[(o.entry,o.kind,o.profileIndex,some o.cost.lanes)]? <|> histories[(o.entry,o.kind,o.profileIndex,(none : Option Nat))]?
    let quote := known.elim (o.cost.quote prices) (o.cost.quoteHistory prices)
    quotes := quotes.push quote
    -- The default is an instruction-expansion budget. Immutable data still
    -- counts in the size objective and in any explicit deployment byte budget.
    let growth := if growthBudget.isSome then quote.growthBytes else quote.growthBytes - o.cost.constantBytes
    let score := quote.rank goal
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
  let mut best : Array Score := #[{}]
  let mut takeFrom : Array (Option Nat) := #[]
  for h : i in [:rows.size] do
    let row := rows[i]
    let pred := predecessor rows i row.start
    let take := best[pred]!.plus row.score
    let skip := best[i]!
    let wins := take.better skip
    best := best.push (if wins then take else skip)
    takeFrom := takeFrom.push (if wins then some pred else none)
  let mut ids := []
  let mut bytes := 0
  let mut next := rows.size
  while next > 0 do
    let i := next - 1
    if let some pred := takeFrom[i]! then
      let row := rows[i]!
      ids := row.offer :: ids
      bytes := bytes + row.bytes
      next := pred
    else next := i
  if bytes > budget then ids := (withinBudget rows budget).reverse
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
