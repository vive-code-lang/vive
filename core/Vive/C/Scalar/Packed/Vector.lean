-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Packed.Terms

/-! Lane semantics of the little-endian Clang ext_vector_type helper.
    Scalar subexpressions use ordinary C conversions. Mixed operations
    broadcast the scalar to the vector element type. Comparisons
    generate mask lanes, and a vector conditional evaluates both arms.
    The memcpy of an entire vector maps the first lane to the low bits. -/
namespace Vive.C.Scalar.Packed.Vector
open Core.IR (LaneWidth LaneOp)

abbrev base (w : LaneWidth) := 2^w.bits
abbrev size (w : LaneWidth) := 64/w.bits
def field (w : LaneWidth) (word i : Nat) := word / 2^(i*w.bits) % base w

inductive Atom where
  | scalar (value : Number)
  | lane (value : Nat)
  | mask (test : Bool)
  deriving DecidableEq, Repr

def Atom.digit (w : LaneWidth) : Atom → Option Nat
  | .scalar n => some ((ty w).pattern n.val)
  | .lane n => some n
  | .mask _ => none

abbrev Context := String → Option Atom

def inputs (s : Sources) (w : LaneWidth) (a b : UInt64) (i : Nat) : Context
  | "a" => some (.scalar (number a))
  | "b" => some (.scalar (number b))
  | "x" => if s = .raw then none else some (.lane (field w a.toNat i))
  | "y" => if s = .both then some (.lane (field w b.toNat i)) else none
  | _ => none

/-- Arithmetic on a vector operand stays at the element width. -/
def lane (w : LaneWidth) (op : Binary) (x y : Nat) : Option Atom :=
  match op with
  | .add => some (.lane ((x+y) % base w))
  | .sub => some (.lane ((base w+x-y) % base w))
  | .mul => some (.lane (x*y % base w))
  | .lt => some (.mask (x<y))
  | .band => some (.lane (x &&& y))
  | .bor => some (.lane (x ||| y))
  | .xor => some (.lane (x ^^^ y))
  | .shl => if y < w.bits then some (.lane (x*2^y % base w)) else none
  | .shr => if y < w.bits then some (.lane (x/2^y)) else none
  | _ => none

def binary (w : LaneWidth) (op : Binary) : Atom → Atom → Option Atom
  | .scalar x,.scalar y => (Scalar.binary op x y).map .scalar
  | x,y => do lane w op (← x.digit w) (← y.digit w)

/-- Numeric syntax shared with the scalar helper reader. A cast
    converting a scalar to the element type can be broadcast at its
    first vector consumer, including assignment to the result vector. -/
def eval (w : LaneWidth) (get : Context) : Expr → Option Atom
  | .load (.outer (.name id)) => get id
  | .literal t n => if 0 ≤ n ∧ n ≤ t.upper then some (.scalar ⟨t,n⟩) else none
  | .cast t x => do
    let .scalar a ← eval w get x | none
    return .scalar (converted t a.val)
  | .binary op x y => do binary w op (← eval w get x) (← eval w get y)
  | .cond c x y => do
    let .mask test ← eval w get c | none
    let a ← (← eval w get x).digit w
    let b ← (← eval w get y).digit w
    return .lane (if test then a else b)
  | _ => none

inductive Operation where
  | element (e : Expr)
  | shuffle (right : Bool) (order : List Nat)
  | sum (width : Nat)
  | dot (width result : Nat)
  deriving Repr, DecidableEq

structure Code where
  reads : Sources
  operation : Operation
  deriving Repr, DecidableEq

def Operation.reduction : Operation → Option Nat
  | .sum n | .dot _ n => some n
  | _ => none

/-- A shuffle index selects one field of two concatenated vectors.
    The second vector is either the original y or a splat of zero. -/
def shuffle (w : LaneWidth) (right : Bool) (a b : Nat) (index : Nat) : Option Nat :=
  if index < size w then some (field w a index)
  else if index < 2*size w then some (if right then field w b (index-size w) else 0)
  else none

def Code.item (p : Code) (w : LaneWidth) (a b : UInt64) (i : Nat) : Option Nat :=
  let x := field w a.toNat i
  let y := field w b.toNat i
  match p.operation with
  | .element expr => (eval w (inputs p.reads w a b i) expr).bind (·.digit w)
  | .shuffle right order => do
    guard (if right then p.reads = .both else p.reads ≠ .raw)
    shuffle w right a.toNat b.toNat (← order[i]?)
  | .sum width => if p.reads ≠ .raw then some (x % 2^width) else none
  | .dot width t =>
    if p.reads = .both then some (((x % 2^width) * (y % 2^width)) % 2^width % 2^t) else none

def Code.contribution (p : Code) (w : LaneWidth) (a b : UInt64) (i : Nat) : Option Nat := do
  let v ← p.item w a b i
  if p.operation.reduction.isSome then return v
  return v * 2^(i*w.bits)

/-- A reduction wraps in its declared unsigned type before conversion
    to the 64-bit return type. A vector stores all its result digits. -/
def Code.apply (p : Code) (w : LaneWidth) (a b : UInt64) : Option Number := do
  let ns ← (List.range (size w)).mapM (p.contribution w a b)
  let width := p.operation.reduction.getD 64
  return converted .u64 (ns.sum % 2^width : Nat)

end Vive.C.Scalar.Packed.Vector
