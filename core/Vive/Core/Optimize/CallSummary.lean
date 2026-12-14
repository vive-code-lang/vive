-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.BitMask
import Vive.Core.IR.Operation

/-! Facts a worker publishes for its callers. A consumer can map formal
positions to actual places without loading the analyses that infer them. -/
namespace Vive.Core

inductive AccessPayload where
  | read (result : Nat)
  | write (value : Arg)
  deriving BEq, Repr, Inhabited

/-- A body equivalent on both exits to a single checked access. Byte fields
    retain their layout. A word owner is indexed in whole cells. -/
structure ExactAccess where
  view : Nat
  index : Arg
  layout : Option ByteLayout
  payload : AccessPayload
  deriving BEq, Repr, Inhabited

def ExactAccess.apply (a : ExactAccess) (slots : List Nat) : Option Op := do
  let word : Arg → Option Arg
    | .lit n => some (.lit n)
    | .reg i => (slots[i]?).map (fun j => .reg j)
  let view ← slots[a.view]?
  let index ← word a.index
  match a.payload with
  | .read result =>
    let dst ← slots[result]?
    return match a.layout with
      | some fmt => .byteLoad dst view index fmt
      | none => .load dst view index
  | .write value =>
    let src ← word value
    return match a.layout with
      | some fmt => .byteStore view index src fmt
      | none => .store view index src

namespace ReturnBounds

/-- At one ordinary exit, index + width ≤ length(view), in the
    units of the view. The coordinates name returned formal positions. -/
structure Fact where
  view : Nat
  index : Nat
  width : Nat
  deriving DecidableEq, Repr, Inhabited

abbrev Row := List Fact

structure Summary where
  worker : String
  success : Row
  refusal : Row
  deriving BEq, Repr, Inhabited

def Summary.atExit (s : Summary) (ok : Bool) := if ok then s.success else s.refusal

/-- The final occurrence supplies the restored actual. An earlier aliased
    formal cannot promise a fact about the value written back after it. -/
def actual? (args : List Nat) (formal : Nat) : Option Nat := do
  let i ← args[formal]?
  guard (!(args.drop (formal+1)).contains i)
  return i

end ReturnBounds

/-- On success, two returned byte windows cover disjoint parts of one input. -/
structure LoanSplit where
  parent : Nat
  left : Nat
  right : Nat
  deriving BEq, Repr, Inhabited

namespace LoanSplit

/-- Only the last writeback supplies an actual. Window formals restore
    their original parent descriptor on both exits. -/
def output? (args : List Nat) (ws : List CallWindow) (i : Nat) : Option Nat :=
  if ws.any (·.position == i) then none else ReturnBounds.actual? args i

@[inline] def actual? (s : LoanSplit) (args : List Nat) (ws : List CallWindow) (width := 1) : Option LoanSplit := do
  guard (ws.all fun w => w.position != s.parent || w.stride == width)
  return ⟨← args[s.parent]?, ← output? args ws s.left, ← output? args ws s.right⟩

end LoanSplit

/-- Comparing two entry words can lead directly to an effect-free success.
    This is a conditional call fact, independent of the worker's other paths. -/
structure EarlySuccess where
  op : IR.Cmp
  left : Arg
  right : Arg
  whenTrue : Bool
  deriving Inhabited, Repr, BEq

/-- Payload observations name storage slots. Descriptor changes are separate:
    writing a byte cannot change the extent of its view. Masks in a call
    summary name formal positions, and masks at an instruction name actuals. -/
structure Footprint where
  reads : BitMask := 0
  writes : BitMask := 0
  descriptors : BitMask := 0
  allocation : Bool := false
  release : Bool := false
  ownership : Bool := false
  fpEnvironment : Bool := false
  external : Bool := false
  deriving BEq, Inhabited, Repr

def Footprint.join (a b : Footprint) : Footprint :=
  ⟨a.reads ||| b.reads, a.writes ||| b.writes, a.descriptors ||| b.descriptors,
   a.allocation || b.allocation, a.release || b.release, a.ownership || b.ownership,
   a.fpEnvironment || b.fpEnvironment, a.external || b.external⟩

private def Footprint.affectsEnvironment (e : Footprint) :=
  e.allocation || e.release || e.fpEnvironment || e.external

def Footprint.observable (e : Footprint) :=
  e.ownership || e.affectsEnvironment

def Footprint.stableExtent (e : Footprint) (slot : Nat) : Bool :=
  !e.external && !e.descriptors.contains slot

/-- The effects accumulated up to an ordinary return include earlier writes
    even if the final operation refuses. Effects on a faulting or divergent
    prefix also appear in `during`. -/
structure CallSummary where
  success : Option Footprint := none
  refusal : Option Footprint := none
  during : Footprint := {}
  mayFault : Bool := false
  mayDiverge : Bool := false
  earlySuccess? : Option EarlySuccess := none
  exactAccess : Option ExactAccess := none
  indices : Option ReturnBounds.Summary := none
  split? : Option LoanSplit := none
  /-- Formal inputs used by a reachable indexed read of inline array storage. -/
  indexedReads? : Option BitMask := none
  deriving Inhabited, Repr, BEq

/-- When every formal is a scalar or a shared reference input, no owner
    crosses the call boundary. An ownership transfer alone describes a
    private value in the callee. Payload writes still affect the caller. -/
def CallSummary.readOnlyForShared (s : CallSummary) : Bool :=
  !s.during.affectsEnvironment && s.during.writes == 0 && s.during.descriptors == 0

def CallSummary.readOnly (s : CallSummary) : Bool :=
  !s.during.ownership && s.readOnlyForShared

def CallSummary.pure (s : CallSummary) : Bool := s.readOnly && s.during.reads == 0

def CallSummary.total (s : CallSummary) : Bool :=
  s.success.isSome && s.refusal.isNone && !s.mayFault && !s.mayDiverge

def CallSummary.unknown (arity : Nat) : CallSummary :=
  let all := BitMask.full arity
  let e : Footprint := ⟨all,all,all,true,true,true,true,true⟩
  {success := some e, refusal := some e, during := e, mayFault := true, mayDiverge := true}

end Vive.Core
