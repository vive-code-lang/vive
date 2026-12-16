-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Implementation
import Vive.Core.Optimize.Loops.Cost

namespace Vive.Core.Loops

structure Offer (p : CheckedProc) (stored : StoredWord.Plan p) where
  entry : Nat
  implementation : Implementation p stored
  members : Array Nat
  cost : Cost
  /-- Identifies observations in a saved profile. Lowering uses the recipe itself. -/
  profileIndex : Nat := 0
  deriving Inhabited

def Offer.kind (o : Offer p stored) := o.implementation.kind

/-- A scalar cycle can skip the guard if every entry reaches the
    header first. Two internal outcomes can start a new run, even
    through the same final jump. -/
private def Info.scalarCycle? (info : Info p) (head : Nat) : Option (Nat → Bool) := do
  let r ← info.atHeader? head
  let forks := fun pc => match p.code[pc]! with
    | .step op yes no => op.canTakeFailure && r.contains no && r.contains yes
    | _ => false
  guard (!r.members.any forks)
  return r.contains

/-- Predecessors that resume the original scalar body past the preflight. -/
def Offer.scalarEdges? (o : Offer p stored) (info : Info p) : Option (Nat → Bool) :=
  let latch := fun i : Nat => some (fun pc => pc == i)
  match o.implementation with
  | .copy site => latch site.loop.postTest
  | .fitted loop => latch loop.latch
  | .finiteFma row => latch row.back
  | .record _ plan => latch plan.back
  | .move _ | .repeatStore _ => info.scalarCycle? o.entry
  | .ordered _ | .lanes _ | .splitLanes _ | .callLanes .. | .affine _ |
      .channels _ | .exchange _ => some o.members.contains
  | _ => none

inductive Disposition where
  | selected | unavailable | cost | budget | overlap
  deriving BEq, Repr, Inhabited

structure Selection (p : CheckedProc) (stored : StoredWord.Plan p) where
  offers : Array (Offer p stored) := #[]
  quotes : Array Quote := #[]
  chosen : Array (Offer p stored) := #[]
  dispositions : Array Disposition := #[]
  /-- Size and speed select from the same candidate list within a frame.
      Equal winners can share a rendered body, including the exact group width. -/
  chosenIds : List Nat := []
  private entries : Std.HashMap Nat Nat := {}
  /-- Disjoint selections give each covered instruction one entry.
      Keep the entry-to-offer index sparse for emission. -/
  private coverage : Std.HashMap Nat Nat := {}
  deriving Inhabited

def Selection.offerAt? (s : Selection p stored) (pc : Nat) :=
  s.entries[pc]?.map (s.offers[·]!)
def Selection.implementationAt? (s : Selection p stored) (pc : Nat) := (s.offerAt? pc).map (·.implementation)

/-- The stored quote also supplies the guard for an unselected fallback.
    A known trip count needs no guard. -/
def Selection.minimumTripsFor (s : Selection p stored) (id : Nat) : Nat :=
  let o := s.offers[id]!
  let direct := match o.implementation with
    | .ordered plan => plan.byteTest
    | .lanes plan => plan.cursors.size == 1 && plan.transfer.any (·.source.layout == .u8) &&
      (p.code[plan.header]? matches some (.step (.cmp .lt ..) ..))
    | _ => false
  if o.cost.trips.isSome || direct then 0 else s.quotes[id]!.breakEven.getD 0

def Selection.minimumTrips (s : Selection p stored) (entry : Nat) : Nat :=
  (s.entries[entry]?.map s.minimumTripsFor).getD 0

def Selection.kindAt? (s : Selection p stored) (pc : Nat) := (s.offerAt? pc).map (·.kind)
def Selection.coveringEntry? (s : Selection p stored) (pc : Nat) := s.coverage[pc]?
def Selection.covered (s : Selection p stored) (pc : Nat) := s.coverage.contains pc
def Selection.dispositionAt (s : Selection p stored) (index : Nat) := s.dispositions[index]!

end Vive.Core.Loops
