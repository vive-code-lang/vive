-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Ordered.Body
import Vive.Core.Optimize.Elision.Stream.Certificate
import Vive.Core.Optimize.Loops.Elements.Plan
import Vive.Core.Optimize.Loops.Objects

/-! Ordered schedules carry the entry facts and recurrences needed by each access. -/
namespace Vive.Core.Loops.Ordered

deriving instance DecidableEq for Span
deriving instance BEq for Trip, Transfer, Destination, Bulk
open Optimizer.Elision (Form)

/-- All accesses in a monotone stream fit if the view has at least
    `fixed + rate * limit` elements. The lowerer tests this by division. -/
structure Window where
  view : Nat
  fixed : Nat
  rate : Nat
  deriving Inhabited

/-- This access takes one complete cell at the current loop coordinate. -/
def counterCell (counter : Nat) (s : Span) : Bool :=
  decide (s.base = .reg counter ∧ 0 < s.width ∧ s.scale = (s.width : Int) ∧
    s.step = s.scale ∧ s.offset = 0)

structure Preflight where
  windows : Array Window := #[]
  separate : Array Span := #[]
  deriving Inhabited

def Preflight.size (f : Preflight) := f.windows.size + f.separate.size

/-- A scalar schedule retains all original operations and side exits. Its span
    proofs apply only after the entry tests and this variant's word guards. -/
structure Counted where
  trip : Trip
  spans : Array Span
  fit : Preflight
  guards : List (Nat × UInt64) := []
  bulk : Option Bulk := none
  motion : Motion.Plan := {}
  arithmetic : Arithmetic.Plan := {}
  fields : FieldRanges.Plan := {}
  deriving Inhabited

/-- Excluding the final iteration leaves this many elements of slack
    at the entry. The gate contributes `fixed + rate * limit`. -/
def Window.margin (w : Window) (t : Trip) (s : Span) : Form :=
  let left := (Form.literal ((w.fixed : Int) + s.step - s.offset - s.width)).plus (.arg t.limit) (w.rate - s.step)
  (left.plus (.term (.word t.counter)) s.step).plus (.arg s.base) (-s.scale)

def Window.eligible (w : Window) (t : Trip) (s : Span) :=
  decide (t.UnitAscent ∧ w.view = s.view ∧ 0 ≤ s.scale ∧ 0 ≤ s.step ∧ 0 ≤ s.offset)

abbrev members (r : Region) := Std.HashSet.ofList r.members.toList

def Window.protects (w : Window) (p : CheckedProc) (r : Region) (t : Trip) (s : Span) :=
  w.eligible t s ∧ Optimizer.Elision.AtEntry p r.header (members r) [w.margin t s]

def Preflight.protects (fit : Preflight) (p : CheckedProc) (r : Region) (t : Trip) (s : Span) :=
  s ∈ fit.separate.toList ∨ ∃ w ∈ fit.windows.toList, w.protects p r t s

/-- The bulk renderer moves the destination width on each lap. Both
    addresses must belong to the preflight and traverse contiguous fields. -/
def Bulk.coveredBy (spans : Array Span) (b : Bulk) : Bool :=
  let covered := fun (s : Span) => decide (s ∈ spans.toList) && s.step.natAbs == b.destination.width &&
    s.width == b.destination.width
  (match b.destination with | .view d => covered d | .append _ => true) &&
    (match b.transfer with | .copy src => covered src | .fill _ => true)

def representable (s : Span) :=
  s.scale.natAbs < UInt64.size && s.step.natAbs < UInt64.size && s.offset.natAbs < UInt64.size

def Counted.parameters (c : Counted) :=
  c.trip.step != 0 && c.trip.step.natAbs < UInt64.size && c.trip.phase.natAbs < UInt64.size &&
    c.spans.toList.all representable

structure Approved (p : CheckedProc) (r : Region) extends Counted where
  requires : List CallFrame.Claim
  projection : Optimizer.Elision.Stream.Certified p r.header (members r) trip guards spans.toList
    (Optimizer.Elision.Stream.frame requires) arithmetic.facts.toList
  coverage : ∀ s ∈ spans.toList, fit.protects p r trip s
  contiguous : bulk.all (Bulk.coveredBy spans)
  literals : toCounted.parameters

instance : CoeOut (Approved p r) Counted := ⟨Approved.toCounted⟩

def Approved.supported (c : Approved p r) (local_ : Thunk CallFrame.Plan) :=
  c.requires.all fun k => local_.get.contains k

inductive Plan (p : CheckedProc) where
  | elements (region : Region) (map : Elements)
  | objects (region : Region) (transfer : ObjectTransfer) (accepted : objectTransfer? p region.header = some transfer)
  | counted (region : Region) (variants : Array (Approved p region))
  | motion (region : Region) (scratch : Motion.Plan)
  deriving Inhabited

def Plan.region : Plan p → Region
  | .objects r _ _ | .elements r _ | .counted r _ | .motion r _ => r

def Plan.byteFill? (plan : Plan p) : Option Span := do
  let .counted _ #[c] := plan | none
  let some {transfer := .fill (.byte _), destination := .view s, remainder := .done, ..} := c.bulk | none
  guard (s.width == 1 && s.step == 1)
  return s

/-- The guarded copy keeps its scalar trip test. Each capacity test
    compares the limit with a byte length, so it needs no lap count. -/
def Plan.byteTest : Plan p → Bool
  | .counted _ #[c] => c.bulk.isNone && c.guards.isEmpty && c.motion.items.isEmpty &&
      c.fields.inputs.isEmpty && !c.arithmetic.bounded && c.fit.separate.isEmpty &&
      c.spans.all (counterCell c.trip.counter) &&
      !c.fit.windows.isEmpty && c.fit.windows.all fun w => w.fixed == 0 && w.rate == 1
  | _ => false

def allAccesses (p : CheckedProc) (region : Region) (covered : Nat → Bool) : Bool :=
  region.members.all fun pc => (Optimizer.Access.atInstr p.code[pc]!).isNone || covered pc

/-- Does an unguarded variant hoist every unresolved indexed access? -/
def Plan.coversAccesses (plan : Plan p) (proved : Nat → Bool) : Bool :=
  match plan with
  | .counted r variants => variants.any fun v => Id.run do
    unless v.guards.isEmpty do return false
    let sites := v.spans.foldl (fun (sites : Std.HashSet Nat) span => sites.insert span.pc) {}
    return allAccesses p r fun pc => sites.contains pc || proved pc
  | _ => false

end Vive.Core.Loops.Ordered
