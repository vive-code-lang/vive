-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Info

namespace Vive.Core.Loops

inductive Target where | c | rust
  deriving BEq, Repr, Inhabited

inductive Goal where | speed | size
  deriving BEq, Repr, Inhabited

def Goal.parse? : String → Option Goal
  | "speed" => some .speed
  | "size" => some .size
  | _ => none

inductive Kind where
  | ordered | lanes | affine
  | structured | short | counted | strip | version | identity | packed | countedMap
  | copy | fill | repeatStore | move | countShifts | byteRun | record
  | finiteFma | linearFold | counterCycle | tableScan | predicate | stridePair | equalFields
  deriving BEq, Hashable, Repr, Inhabited

/-- Estimated dynamic work saved, work spent on guards/setup, and static growth. -/
structure Cost where
  saved : Nat
  setup : Nat := 0
  growth : Int := 0
  deriving Repr, Inhabited

/-- The typed recipe owns its evidence. An offer describes the region it consumes
    and the cost of emitting that recipe. The index selects its concrete payload. -/
structure Offer where
  entry : Nat
  kind : Kind
  members : Array Nat
  targets : List Target
  cost : Cost
  index : Nat := 0
  deriving Repr, Inhabited

inductive Disposition where
  | selected | target | unavailable | cost | overlap
  deriving BEq, Repr, Inhabited

structure Selection where
  offers : Array Offer := #[]
  chosen : Array Offer := #[]
  dispositions : Array Disposition := #[]
  private entries : Std.HashMap Nat Offer := {}
  private coverage : Std.HashSet Nat := {}
  deriving Inhabited

def Selection.offerAt? (s : Selection) (pc : Nat) := s.entries[pc]?
def Selection.kindAt? (s : Selection) (pc : Nat) := (s.offerAt? pc).map (·.kind)
def Selection.covered (s : Selection) (pc : Nat) := s.coverage.contains pc
def Selection.dispositionAt (s : Selection) (index : Nat) := s.dispositions[index]!

/-- Lay each natural loop in one interval, independently of the numeric order of
    its labels. A sibling fusion reserves the interval joining its two regions. -/
def ranks (info : Info p) : Array Nat := Id.run do
  let mut orders : Std.HashMap Nat (Array Nat) := {}
  let flatten := fun (members children : Array Nat) (built : Std.HashMap Nat (Array Nat)) => Id.run do
    if children.isEmpty then return members
    let mut childAt : Std.HashMap Nat Nat := {}
    for child in children do
      for pc in built[child]! do childAt := childAt.insert pc child
    let mut seen : Std.HashSet Nat := {}
    let mut order := #[]
    for pc in members do
      if let some child := childAt[pc]? then
        unless seen.contains child do
          order := order ++ built[child]!
          seen := seen.insert child
      else order := order.push pc
    return order
  let mut roots := #[]
  for region in info.regions do
    orders := orders.insert region.header (flatten region.members region.children orders)
    if region.parent.isNone then roots := roots.push region.header
  let order := flatten (Array.range p.code.size) roots orders
  let mut result := Array.replicate order.size 0
  for h : i in [:order.size] do result := result.set! order[i] i
  return result

private structure Score where
  primary : Int := 0
  secondary : Int := 0
  deriving Inhabited

private def Score.plus (a b : Score) : Score :=
  ⟨a.primary + b.primary, a.secondary + b.secondary⟩

private def Score.better (a b : Score) : Bool :=
  a.primary > b.primary || (a.primary == b.primary && a.secondary > b.secondary)

private def Cost.score (c : Cost) (goal : Goal) : Score :=
  let work := Int.ofNat c.saved - Int.ofNat c.setup
  match goal with
  | .speed => ⟨work, -c.growth⟩
  | .size => ⟨-c.growth, work⟩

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

/-- Weighted interval selection compares a whole-region recipe with the sum of its
    best disjoint children. A tied score retains the earlier selection. -/
def choose (rank : Array Nat) (target : Target) (goal : Goal) (offers : Array Offer)
    (available : Offer → Bool := fun _ => true) : Selection := Id.run do
  if offers.isEmpty then return {}
  let mut reasons := Array.replicate offers.size Disposition.overlap
  let mut rows := #[]
  for h : i in [:offers.size] do
    let o := offers[i]
    let score := o.cost.score goal
    if !o.targets.contains target then reasons := reasons.set! i .target
    else if !available o then reasons := reasons.set! i .unavailable
    else if !score.better {} then reasons := reasons.set! i .cost
    else
      let atEntry := rank[o.entry]!
      let (first,last) := o.members.foldl (fun (a,b) pc =>
        let pos := rank[pc]!
        (min a pos, max b pos)) (atEntry,atEntry)
      rows := rows.push (⟨i,first,last+1,score⟩ : Interval)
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
  let mut chosen := #[]
  let mut entries := {}
  let mut coverage : Std.HashSet Nat := {}
  let mut next := rows.size
  while next > 0 do
    let i := next - 1
    if let some pred := takeFrom[i]! then
      let id := rows[i]!.offer
      let o := offers[id]!
      reasons := reasons.set! id .selected
      chosen := chosen.push o
      entries := entries.insert o.entry o
      coverage := o.members.foldl (fun s pc => s.insert pc) (coverage.insert o.entry)
      next := pred
    else next := i
  return ⟨offers,chosen.reverse,reasons,entries,coverage⟩

end Vive.Core.Loops
