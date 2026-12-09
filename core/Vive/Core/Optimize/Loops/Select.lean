-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Implementation
import Vive.Core.Optimize.Loops.Pricing

namespace Vive.Core.Loops

inductive Goal where | speed | size
  deriving BEq, Repr, Inhabited

def Goal.parse? : String → Option Goal
  | "speed" => some .speed
  | "size" => some .size
  | _ => none

structure Offer (p : CheckedProc) (stored : StoredWord.Plan p) where
  entry : Nat
  implementation : Implementation p stored
  members : Array Nat
  cost : Cost
  /-- Identifies observations in a saved profile. Lowering uses the recipe itself. -/
  profileIndex : Nat := 0
  deriving Inhabited

def Offer.kind (o : Offer p stored) := o.implementation.kind

/-- A whole-loop fast path tests its assumptions on an outside edge. Its
    scalar tail, a replay and all subsequent scalar backedges use the original
    header without retrying the same speculative guard. -/
def Offer.entersFrom (o : Offer p stored) (source : Option Nat) : Bool :=
  ((o.kind matches .ordered | .span | .lanes | .affine | .channels | .short) ||
    (o.implementation matches .exchange _)) && source.all fun pc => !o.members.contains pc

inductive Disposition where
  | selected | unavailable | cost | budget | overlap
  deriving BEq, Repr, Inhabited

abbrev Histories := Std.HashMap (Nat × Kind × Nat × Option Nat) History

structure Policy where
  prices : Prices := {}
  growthBytes : Option Nat := none
  histories : Histories := {}
  laneWidths : List Nat := []
  deriving Inhabited

abbrev PolicyFile := Std.HashMap String Policy

structure Selection (p : CheckedProc) (stored : StoredWord.Plan p) where
  prices : Prices := {}
  offers : Array (Offer p stored) := #[]
  quotes : Array Quote := #[]
  chosen : Array (Offer p stored) := #[]
  dispositions : Array Disposition := #[]
  /-- Size and speed select from the same candidate list within a frame.
      Equal winners can share a rendered body, including the exact group width. -/
  chosenIds : List Nat := []
  private entries : Std.HashMap Nat (Offer p stored) := {}
  private coverage : Std.HashSet Nat := {}
  deriving Inhabited

def Selection.offerAt? (s : Selection p stored) (pc : Nat) := s.entries[pc]?
def Selection.implementationAt? (s : Selection p stored) (pc : Nat) := (s.offerAt? pc).map (·.implementation)

/-- Zero means there is no additional trip guard (including when the
    original trip was known during selection). -/
def Offer.minimumTrips (offer : Offer p stored) (prices : Prices) : Nat :=
  if offer.cost.trips.isSome then 0 else (offer.cost.quote prices).breakEven.getD 0

def Selection.minimumTrips (s : Selection p stored) (entry : Nat) : Nat :=
  ((s.offerAt? entry).map (·.minimumTrips s.prices)).getD 0

def Selection.kindAt? (s : Selection p stored) (pc : Nat) := (s.offerAt? pc).map (·.kind)
def Selection.covered (s : Selection p stored) (pc : Nat) := s.coverage.contains pc
def Selection.dispositionAt (s : Selection p stored) (index : Nat) := s.dispositions[index]!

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

private def withinBudget (rows : Array Interval) (quotes : Array Quote)
    (budget : Nat) : List Nat := Id.run do
  let mut frontiers : Array (Array Alternative) := #[#[{}]]
  for h : i in [:rows.size] do
    let row := rows[i]
    let bytes := quotes[row.offer]!.growthBytes.toNat
    let mut alternatives := frontiers[i]!
    for previous in frontiers[predecessor rows i row.start]! do
      if previous.bytes + bytes ≤ budget then
        alternatives := alternatives.push ⟨previous.bytes+bytes,previous.score.plus row.score,row.offer :: previous.chosen⟩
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
  let mut budgetQuotes := #[]
  for h : i in [:offers.size] do
    let o := offers[i]
    let known := if histories.isEmpty then none else
      histories[(o.entry,o.kind,o.profileIndex,some o.cost.lanes)]? <|> histories[(o.entry,o.kind,o.profileIndex,(none : Option Nat))]?
    let quote := known.elim (o.cost.quote prices) (o.cost.quoteHistory prices)
    quotes := quotes.push quote
    -- The default is an instruction-expansion budget. Immutable data still
    -- counts in the size objective and in any explicit deployment byte budget.
    let charged := if growthBudget.isSome then quote else
      {quote with growthBytes := quote.growthBytes - o.cost.constantBytes}
    budgetQuotes := budgetQuotes.push charged
    let score := quote.rank goal
    if !available o then reasons := reasons.set! i .unavailable
    else if !score.better {} then reasons := reasons.set! i .cost
    else
      let atEntry := rank[o.entry]!
      let (first,last) := o.members.foldl (fun (a,b) pc =>
        let pos := rank[pc]!
        (min a pos, max b pos)) (atEntry,atEntry)
      if charged.growthBytes > (budget : Int) then
        reasons := reasons.set! i .budget
      else rows := rows.push (⟨i,first,last+1,score⟩ : Interval)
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
      let id := rows[i]!.offer
      ids := id :: ids
      bytes := bytes + budgetQuotes[id]!.growthBytes.toNat
      next := pred
    else next := i
  if bytes > budget then ids := (withinBudget rows budgetQuotes budget).reverse
  let mut chosen := #[]
  let mut entries := {}
  let mut coverage : Std.HashSet Nat := {}
  for id in ids do
    let o := offers[id]!
    reasons := reasons.set! id .selected
    chosen := chosen.push o
    entries := entries.insert o.entry o
    coverage := o.members.foldl (fun s pc => s.insert pc) (coverage.insert o.entry)
  return ⟨prices,offers,quotes,chosen,reasons,ids,entries,coverage⟩

end Vive.Core.Loops
