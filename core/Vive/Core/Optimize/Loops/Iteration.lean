-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

namespace Vive.Core.Loops

inductive TripKind where
  | exact | upper
  deriving BEq, Repr, Inhabited

/-- The comparison which admits another lap, normalized with the induction
    variable on the left. The limit and counter are read on entry to the region. -/
structure Trip where
  test : Nat
  counter : Nat
  step : Int
  phase : Int
  limit : IR.Arg
  relation : IR.WordRelation
  body : Nat
  exit : Nat
  postTest : Bool
  kind : TripKind
  deriving Inhabited

/-- Strict unit traversals test the current counter before each lap. -/
abbrev Trip.UnitAscent (t : Trip) : Prop :=
  t.postTest = false ∧ t.phase = 0 ∧ t.step = 1 ∧ t.relation = .less

abbrev Trip.UnitDescent (t : Trip) : Prop :=
  t.postTest = false ∧ t.phase = 0 ∧ t.step = -1 ∧ t.relation = .greater

/-- The exact lap count of a strict, pre-tested unit traversal is the
    saturating difference of these unsigned bounds. Its last update reaches
    the limit, including when the limit is an endpoint of the word range. -/
def Trip.distance? (t : Trip) : Option (IR.Arg × IR.Arg) :=
  if t.UnitAscent then some (t.limit,.reg t.counter)
  else if t.UnitDescent then some (.reg t.counter,t.limit)
  else none

namespace Counting

def inWord (x : Int) : Bool := 0 ≤ x && x < (UInt64.size : Int)

def active : IR.WordRelation → Int → Int → Prop
  | .less, x, y => x < y
  | .atMost, x, y => x ≤ y
  | .greater, x, y => y < x
  | .atLeast, x, y => y ≤ x
  | .equal, x, y => x = y
  | .different, x, y => x ≠ y

instance (r : IR.WordRelation) (x y : Int) : Decidable (active r x y) := by
  cases r <;> unfold active <;> infer_instance

def crossing? (distance stride : Int) : Option Nat :=
  if 0 < stride then some ((distance.toNat-1)/stride.toNat + 1) else none

def firstFalse? (relation : IR.WordRelation) (first stop step : Int) : Option Nat :=
  if ¬active relation first stop then some 0 else
    match relation with
    | .less => crossing? (stop-first) step
    | .atMost => crossing? (stop-first+1) step
    | .greater => crossing? (first-stop) (-step)
    | .atLeast => crossing? (first-stop+1) (-step)
    | .equal => some 1
    | .different =>
      let gap := stop-first
      if gap % step == 0 && 0 < gap/step then some (gap/step).toNat else none

end Counting
open Counting

/-- Count in mathematical integers. A guard miss covers a wrapping induction
    or an equality bound which the stride skips. A post-test executes one lap
    before its first comparison. With side exits this count bounds body visits. -/
def Trip.count? (t : Trip) (start limit : Nat) : Option Nat := do
  let first := (start : Int) + t.phase
  guard (t.step != 0 && start < UInt64.size && limit < UInt64.size && inWord first)
  let k ← firstFalse? t.relation first limit t.step
  let count := k + (if t.postTest then 1 else 0)
  guard (inWord (first + k * t.step) && inWord ((start : Int) + count * t.step))
  return count

def Trip.testHolds (t : Trip) (start limit lap : Nat) : Prop :=
  active t.relation ((start : Int) + t.phase + (lap : Int)*t.step) limit

/-- An indexed access at one original site. Its first mathematical index is
    `scale * base + offset`; subsequent laps add `step`. The base operand
    is available at the loop header. Extent stability is a separate obligation. -/
structure Span where
  pc : Nat
  view : Nat
  width : Nat
  base : IR.Arg
  scale : Int
  offset : Int
  step : Int
  deriving Repr, Inhabited

def Span.index (s : Span) (base lap : Nat) : Int :=
  s.scale * base + s.offset + s.step * lap

/-- A zero-trip loop never reads either endpoint. An extent in Core's word
    domain makes the successful check also a proof that the index did not wrap. -/
def Span.fits (s : Span) (base count extent : Nat) : Bool :=
  count == 0 || (extent < UInt64.size &&
    let first := s.index base 0
    let last := s.index base (count-1)
    0 ≤ min first last && max first last + (s.width : Int) ≤ (extent : Int))

end Vive.Core.Loops
