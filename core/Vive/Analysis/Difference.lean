-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison

namespace Vive.Analysis.Difference

/-- Scalar words and descriptor extents have separate identities. -/
inductive Value where
  | zero | word (slot : Nat) | extent (slot : Nat)
  deriving DecidableEq, Hashable, Inhabited, Repr

def Value.untouched (writes : Option (List Nat)) : Value → Bool
  | .zero => true
  | .word i | .extent i => writes.any (!·.contains i)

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

def Facts.explicit (f : Facts) (a b : Value) :=
  (f.gaps.find? fun e => e.low == a && e.high == b).map Gap.width

def Facts.bound (f : Facts) (a b : Value) : Option Nat :=
  match f.explicit a b with
  | some n => some n
  | none => if a == b || a == .zero || (f.explicit a .zero).isSome then some 0 else none

private def common (other : Facts) (e : Gap) : Option Gap :=
  (other.bound e.low e.high).map fun n => {e with width := min e.width n}

/-- Either predecessor can supply an explicit key for a fact implicit on the
    other path (in particular, zero is below every unsigned value). -/
def meet (a b : Facts) : Facts :=
  ⟨a.gaps.filterMap (common b) ++ b.gaps.filterMap (fun e =>
    if (a.explicit e.low e.high).isSome then none else common a e),
   a.definitions.filter b.definitions.contains⟩

/-- A shrinking loop-carried gap descends through the widths requested by
    this procedure. The independent closure check validates the final state. -/
def widen (widths : List Nat) (old incoming : Facts) : Facts :=
  let common := meet old incoming
  {common with gaps := common.gaps.map fun e =>
    if (old.explicit e.low e.high).any (· > e.width) then
      {e with width := widths.foldl (fun n w => if w ≤ e.width then max n w else n) 0}
    else e}

def Facts.kill (f : Facts) (writes : Option (List Nat)) : Facts :=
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

inductive Action where
  | keep
  | establish (low high : Value) (width : Nat)
  | copy (dst src : Nat)
  | subtract (dst low high : Nat)
  | retreat (dst src amount : Nat)
  | advance (dst src amount : Nat)
  | compare (a b : Nat) (relation : Core.IR.WordRelation)
  deriving DecidableEq, Inhabited

def Action.operands : Action → List Value
  | .keep => []
  | .establish a b _ => [a,b]
  | .copy d s | .retreat d s _ | .advance d s _ | .compare d s _ => [.word d,.word s]
  | .subtract d a b => [.word d,.word a,.word b]

structure Transfer where
  writes : Option (List Nat)
  action : Action
  deriving DecidableEq

def Transfer.apply (t : Transfer) (input : Facts) : Facts :=
  let f := input.kill t.writes
  match t.action with
  | .keep => f
  | .establish low high k => (f.add ⟨low,high,k⟩).resolve
  | .copy d s =>
    let defs := input.definitions.filterMap fun x =>
      if x.result == .word s && x.low.untouched t.writes && x.high.untouched t.writes
      then some {x with result := .word d} else none
    {(f.add ⟨.word d,.word s,0⟩) with definitions := defs ++ f.definitions}
  | .subtract d a b =>
    if (input.bound (.word a) (.word b)).isSome then
      {f with definitions := ⟨.word d,.word a,.word b⟩ :: f.definitions}
    else f
  | .retreat d s n =>
    if !(input.bound .zero (.word s)).any (n ≤ ·) then f else
      let shifted := if d == s then f else f.add ⟨.word d,.word s,n⟩
      input.gaps.foldl (fun acc e =>
        if e.low == .word s && e.high.untouched t.writes
        then acc.add ⟨.word d,e.high,e.width+n⟩ else acc) shifted
  | .advance d s n =>
    input.gaps.foldl (fun acc e =>
      if e.low == .word s && n ≤ e.width && e.high.untouched t.writes
      then acc.add ⟨.word d,e.high,e.width-n⟩ else acc) f
  | .compare a b rel => ((f.order (.word a) (.word b) rel).order (.word b) (.word a) rel.flip).resolve

end Vive.Analysis.Difference
