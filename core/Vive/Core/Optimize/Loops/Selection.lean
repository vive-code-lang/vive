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

/-- A whole-loop fast path tests its assumptions on an outside edge. Its
    scalar tail, a replay and all subsequent scalar backedges use the original
    header without retrying the same speculative guard. -/
def Offer.entersFrom (o : Offer p stored) (source : Option Nat) : Bool :=
  ((o.kind matches .ordered | .span | .lanes | .affine | .channels | .short) ||
    (o.implementation matches .exchange _)) && source.all fun pc => !o.members.contains pc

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
  if s.offers[id]!.cost.trips.isSome then 0 else s.quotes[id]!.breakEven.getD 0

def Selection.minimumTrips (s : Selection p stored) (entry : Nat) : Nat :=
  (s.entries[entry]?.map s.minimumTripsFor).getD 0

def Selection.kindAt? (s : Selection p stored) (pc : Nat) := (s.offerAt? pc).map (·.kind)
def Selection.coveringEntry? (s : Selection p stored) (pc : Nat) := s.coverage[pc]?
def Selection.covered (s : Selection p stored) (pc : Nat) := s.coverage.contains pc
def Selection.dispositionAt (s : Selection p stored) (index : Nat) := s.dispositions[index]!

end Vive.Core.Loops
