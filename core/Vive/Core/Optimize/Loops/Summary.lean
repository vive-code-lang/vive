-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.CallSummary
import Vive.Core.Optimize.IndexedAccess
import Vive.Core.Optimize.Loops.Info
import Vive.Core.Optimize.Loops.Iteration

/-! Facts about one region of a checked worker. Selection and emission
use this summary without importing the analyses that construct it. -/
namespace Vive.Core.Loops

/-- An event whose order another observer can distinguish. Payload accesses
    have separate dependence tests, which can admit a different schedule. -/
inductive Barrier where
  | external | allocation | release | ownership | fpEnvironment | fault | divergence
  deriving BEq, Inhabited, Repr

def Barrier.describe : Barrier → String
  | .external => "an external operation may observe or replace the backing allocation"
  | .allocation => "allocation can change storage and may refuse"
  | .release => "storage can be released"
  | .ownership => "ownership can change"
  | .fpEnvironment => "arithmetic observes the floating-point environment"
  | .fault => "an operation can fault before later effects"
  | .divergence => "an operation may never return"

structure RegionEffects where
  /-- All effects, including the prefix of a fault or nonreturning call. -/
  footprint : Footprint := {}
  /-- Effects on edges whose next instruction is still inside this region. -/
  continuing : Footprint := {}
  /-- First observable site in source order. -/
  barrier : Option (Nat × Barrier) := none
  deriving Inhabited, Repr

def RegionEffects.stableExtent (e : RegionEffects) (slot : Nat) :=
  e.continuing.stableExtent slot

/-- Values with one definition outside the given natural loop. -/
def invariant (r : Region) : SSA.Value → Bool
  | .input _ | .literal _ | .boolean _ => true
  | .result pc .. | .param pc _ => !r.contains pc
  | .vacant => false

structure Recurrence where
  value : SSA.Value
  home : Nat
  initial : List (SSA.Edge × SSA.Value)
  step : Int
  deriving Repr, Inhabited

structure Facts (p : CheckedProc) where
  effects : Thunk RegionEffects := Thunk.mk fun _ => {}
  recurrences : Array Recurrence := #[]
  trip : Option Trip := none
  sites : Array Nat := #[]
  accesses : Array Span := #[]
  guards : List (Nat × UInt64) := []

instance : Inhabited (Facts p) := ⟨{}⟩

def Facts.unitCursors (facts : Facts p) : Array Nat :=
  facts.recurrences.filterMap fun r => if r.step == 1 then some r.home else none

def Facts.knownLaps (f : Facts p) : Option Nat := do
  let trip ← f.trip
  let .lit limit := trip.limit | none
  let rec ← f.recurrences.find? (·.home == trip.counter)
  let (_, .literal first) ← rec.initial.head? | none
  guard (rec.initial.all fun (_,v) => v == .literal first)
  trip.count? first.toNat limit.toNat

/-- Match each access in the region to its inferred span. Both lists are in
    instruction order. Some sites lack a span until a variant is selected. -/
@[inline] def Facts.foldAccesses {p : CheckedProc} (f : Facts p) (init : α)
    (visit : α → Nat → Optimizer.Access → Bool → α) : α := Id.run do
  let mut cursor := 0
  let mut out := init
  for pc in f.sites do
    let some access := Optimizer.Access.streamAt p pc | continue
    let known := f.accesses[cursor]?.any (·.pc == pc)
    if known then cursor := cursor + 1
    out := visit out pc access known
  return out

def Span.writes (s : Span) (p : CheckedProc) : Bool :=
  p.code[s.pc]! matches .step (.store ..) .. | .step (.byteStore ..) ..

end Vive.Core.Loops
