-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.Loops.Affine

open IR (Arg Bin)

/-- One coefficient of a checked index. A constant divisor represents the
    floor used by image subsampling. Coordinates are numbered in source order. -/
structure Term where
  axis : Nat
  scale : Nat
  divisor : Nat := 1
  deriving DecidableEq, Hashable, Repr, Inhabited

structure Index where
  terms : List Term := []
  offset : Nat := 0
  base : Option Nat := none
  deriving BEq, Repr, Inhabited

def Index.coordinate (axis : Nat) : Index := {terms := [⟨axis,1,1⟩]}
def Index.constant? (i : Index) :=
  if i.terms.isEmpty && i.base.isNone then some i.offset else none

def Index.eval (i : Index) (coord origin : Nat → Nat) :=
  i.terms.foldl (fun sum t => sum + t.scale * (coord t.axis / t.divisor))
    ((i.base.map origin).getD 0 + i.offset)

/-- Terms stay in axis order. Combining an axis requires the same
    divisor. Inserting one term touches only the matching coefficient. -/
def Term.add? (t : Term) : List Term → Option (List Term)
  | [] => some [t]
  | u::rest =>
    if t.axis < u.axis then some (t :: u :: rest)
    else if t.axis == u.axis then
      if u.divisor == t.divisor then some ({u with scale := u.scale+t.scale} :: rest) else none
    else (t.add? rest).map (u :: ·)

def Index.add? (a b : Index) : Option Index := do
  guard (a.base.isNone || b.base.isNone)
  let terms ← b.terms.foldlM (fun us t => t.add? us) a.terms
  return ⟨terms,a.offset+b.offset,a.base.orElse fun _ => b.base⟩

def Index.scale? (a : Index) (k : Nat) : Option Index := do
  if k == 0 then return {}
  guard (a.base.isNone || k == 1)
  return {a with terms := a.terms.map fun t => {t with scale := t.scale*k}, offset := a.offset*k}

def Index.divideAxis? (a : Index) (d : Nat) : Option Index := do
  guard (a.base.isNone && a.offset == 0)
  let [t] := a.terms | none
  guard (t.scale == 1)
  return {terms := [{t with divisor := t.divisor*d}]}

/-- Project a Core word operation to a monotone byte index. Arithmetic in a
    fully constant expression keeps its original word semantics. A consumer
    proves the dynamic index and its access width fit before using it. -/
def Index.binary? (op : Bin) (a b : Index) : Option Index := do
  if let some x := a.constant? then
    if let some y := b.constant? then
      return {offset := (op.eval x.toUInt64 y.toUInt64).toNat}
  match op with
  | .add => a.add? b
  | .mul =>
    if let some k := a.constant? then b.scale? k else a.scale? (← b.constant?)
  | .shl => a.scale? (2^((← b.constant?)%64))
  | .shr => a.divideAxis? (2^((← b.constant?)%64))
  | _ => none

/-- The upper limit is evaluated in the frame at this source loop's entry.
    A dependent limit also records its expression in preceding coordinates. -/
structure Dimension where
  home : Nat
  limit : Arg
  maximum : Option Nat
  dependent : Option Index := none
  deriving Repr, Inhabited

structure Relation where
  view : Nat
  index : Index
  width : Nat
  write : Bool
  deriving BEq, Repr, Inhabited

/-- Inner axes whose order stays fixed execute their original point program.
    In particular, a reduction seed and all of its ordered updates stay
    within the enclosing point when an outer pair is interchanged or tiled. -/
inductive Action where
  | site (pc : Nat)
  | repeatAxis (axis : Nat) (body : List Action)
  deriving Inhabited

private partial def flatten : List Action → List Nat
  | [] => []
  | .site pc :: rest => pc :: flatten rest
  | .repeatAxis _ body :: rest => flatten body ++ flatten rest

def Action.sites (actions : List Action) := (flatten actions).toArray

end Vive.Core.Loops.Affine
