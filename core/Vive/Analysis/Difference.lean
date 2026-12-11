-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

namespace Vive.Analysis.Difference

/-- Scalar words and descriptor extents have separate identities. -/
inductive Value where
  | zero | word (slot : Nat) | version (home stamp : Nat) | result (home : Nat) | extent (slot : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

abbrev Values := Value → Nat

def Value.untouched (writes : Option (List Value)) (v : Value) :=
  v == .zero || writes.any (!·.contains v)

structure Gap where
  low : Value
  high : Value
  width : Nat
  deriving DecidableEq, Inhabited, Repr

/-- result + low ≤ high. A checked subtraction establishes this only when
    its operands are ordered. A later lower bound on result strengthens the gap. -/
structure Difference where
  result : Value
  low : Value
  high : Value
  deriving DecidableEq, Inhabited, Repr

structure Facts where
  gaps : List Gap := []
  definitions : List Difference := []
  deriving DecidableEq, Inhabited

def Facts.explicit (f : Facts) (a b : Value) := find f.gaps
where
  find : List Gap → Option Nat
    | [] => none
    | g :: gs => if g.low == a && g.high == b then some g.width else find gs

@[inline] private def implicitBound (low high : Value) (knownZero : Value → Bool) :=
  low == high || low == .zero || knownZero low

def Facts.bound (f : Facts) (a b : Value) : Option Nat :=
  match f.explicit a b with
  | some n => some n
  | none => if implicitBound a b (fun x => (f.explicit x .zero).isSome) then some 0 else none

/-- A projection may forget arbitrary relations. Every relation it retains
    must follow from the predecessor, including unsigned zero bounds. -/
def Facts.coveredBy (stored incoming : Facts) : Bool :=
  stored == incoming ||
    (stored.gaps.all (fun g => (incoming.bound g.low g.high).any (g.width ≤ ·)) &&
     stored.definitions.all incoming.definitions.contains)

private def common (other : Facts) (e : Gap) : Option Gap :=
  (other.bound e.low e.high).map fun n => {e with width := min e.width n}

/-- Either predecessor can supply an explicit key for a fact implicit on the
    other path (in particular, zero is below every unsigned value). -/
def meet (a b : Facts) : Facts :=
  -- The first pass visits every explicit key of a. Only an implicit
  -- zero-width bound can add a new key in the second pass.
  let zeros := a.gaps.filterMap fun e => if e.high == .zero then some e.low else none
  ⟨a.gaps.filterMap (common b) ++ b.gaps.filterMap (fun e =>
    if implicitBound e.low e.high zeros.contains && (a.explicit e.low e.high).isNone then
      some {e with width := 0} else none),
   a.definitions.filter b.definitions.contains⟩

/-- A shrinking loop-carried gap descends through the widths requested by
    this procedure. The independent closure check validates the final state. -/
def widen (widths : List Nat) (old incoming : Facts) : Facts :=
  let common := meet old incoming
  {common with gaps := common.gaps.map fun e =>
    if (old.explicit e.low e.high).any (· > e.width) then
      {e with width := widths.foldl (fun n w => if w ≤ e.width then max n w else n) 0}
    else e}

def Facts.kill (f : Facts) (writes : Option (List Value)) : Facts :=
  if writes == some [] then f else
    ⟨f.gaps.filter fun e => e.low.untouched writes && e.high.untouched writes,
     f.definitions.filter fun d => d.result.untouched writes && d.low.untouched writes && d.high.untouched writes⟩

def insert (e : Gap) : List Gap → List Gap
  | [] => [e]
  | h :: t =>
    if h.low == e.low && h.high == e.high then {h with width := max h.width e.width} :: t
    else h :: insert e t

/-- An insertion composes all already-known prefixes and suffixes of this
    edge. Each new path crosses the inserted edge once. -/
def Facts.add (f : Facts) (edge : Gap) : Facts :=
  if edge.low == edge.high || (edge.low == .zero && edge.width == 0) || (f.explicit edge.low edge.high).any (· ≥ edge.width) then f else
  let left := ⟨edge.low,edge.low,0⟩ :: f.gaps.filter (·.high == edge.low)
  let right := ⟨edge.high,edge.high,0⟩ :: f.gaps.filter (·.low == edge.high)
  let gaps := left.foldl (fun gs l => right.foldl (fun gs r =>
    if l.low == r.high then gs else insert ⟨l.low,r.high,l.width + edge.width + r.width⟩ gs) gs) f.gaps
  {f with gaps}

/-- A lower bound can arrive through another comparison or a composed path.
    Translate it through each surviving subtraction definition. -/
def Facts.resolve (f : Facts) : Facts :=
  f.definitions.foldl (fun acc d => match acc.explicit .zero d.result with
    | some n => acc.add ⟨d.low,d.high,n⟩
    | none => acc) f

def Facts.order (f : Facts) (a b : Value) (rel : Core.IR.WordRelation) : Facts :=
  match rel with
  | .less => f.add ⟨a,b,1⟩
  | .atMost | .equal => f.add ⟨a,b,0⟩
  | .different => if (f.bound a b).isSome then f.add ⟨a,b,1⟩ else f
  | _ => f

/-- Parallel copy at a control-flow edge. A reused destination loses its previous
    dynamic definition. Apply all substitutions to the same incoming facts. -/
@[specialize] def Facts.rename (f : Facts) (name : Value → Option Value) : Facts :=
  ⟨f.gaps.filterMap fun e => do return ⟨← name e.low, ← name e.high, e.width⟩,
   f.definitions.filterMap fun e => do return ⟨← name e.result, ← name e.low, ← name e.high⟩⟩

inductive Action where
  | keep
  | establish (low high : Value) (width : Nat)
  | copy (dst src : Value)
  | subtract (dst low high : Value)
  | retreat (dst src : Value) (amount : Nat)
  | advance (dst src : Value) (amount : Nat)
  | compare (a b : Value) (relation : Core.IR.WordRelation)
  deriving DecidableEq, Inhabited

def Action.operands : Action → List Value
  | .keep => []
  | .establish a b _ => [a,b]
  | .copy d s | .retreat d s _ | .advance d s _ | .compare d s _ => [d,s]
  | .subtract d a b => [d,a,b]

/-- Relationships between incoming and outgoing coordinates guaranteed by
    each abstract operation. -/
def Action.Permits (s t : Values) : Action → Prop
  | .keep => True
  | .establish a b k => t a + k ≤ t b
  | .copy d src => t d ≤ s src ∧ t src = s src
  | .subtract d a b => s a ≤ s b → t d+t a ≤ t b
  | .advance d src n => t d ≤ s src+n
  | .compare a b rel => rel.holds (t a) (t b)
  | .retreat d src n => n ≤ s src → t d + n ≤ s src ∧
      (d ≠ src → t src = s src)

instance (a : Action) (s t : Values) : Decidable (a.Permits s t) := by
  cases a <;> unfold Action.Permits <;> try infer_instance
  next _ _ rel => cases rel <;> unfold Core.IR.WordRelation.holds <;> infer_instance

structure Transfer where
  writes : Option (List Value)
  action : Action
  deriving DecidableEq

def Transfer.apply (t : Transfer) (input : Facts) : Facts :=
  let f := input.kill t.writes
  match t.action with
  | .keep => f
  | .establish low high k => (f.add ⟨low,high,k⟩).resolve
  | .copy d s =>
    let defs := input.definitions.filterMap fun x =>
      if x.result == s && x.low.untouched t.writes && x.high.untouched t.writes
      then some {x with result := d} else none
    {(f.add ⟨d,s,0⟩) with definitions := defs ++ f.definitions}
  | .subtract d a b =>
    if (input.bound a b).isSome then
      {f with definitions := ⟨d,a,b⟩ :: f.definitions}
    else f
  | .retreat d s n =>
    if !(input.bound .zero s).any (n ≤ ·) then f else
      let shifted := if d == s then f else f.add ⟨d,s,n⟩
      input.gaps.foldl (fun acc e =>
        if e.low == s && e.high.untouched t.writes
        then acc.add ⟨d,e.high,e.width+n⟩ else acc) shifted
  | .advance d s n =>
    input.gaps.foldl (fun acc e =>
      if e.low == s && n ≤ e.width && e.high.untouched t.writes
      then acc.add ⟨d,e.high,e.width-n⟩ else acc) f
  | .compare a b rel => ((f.order a b rel).order b a rel.flip).resolve

end Vive.Analysis.Difference
