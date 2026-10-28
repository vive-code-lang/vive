import Vive.IEEE.Sqrt

/-! Executable scalar IEEE reference. Finite intermediates use unbounded integers.
    A finite input represents significand × 2^scale. -/
namespace Vive.IEEE

inductive Precision where | binary32 | binary64
  deriving Repr, DecidableEq, Inhabited

def Precision.spelling : Precision → String | .binary32 => "f32" | .binary64 => "f64"

inductive Binary where | add | sub | mul | div
  deriving Repr, Inhabited

def Precision.fractionBits : Precision → Nat | .binary32 => 23 | .binary64 => 52
def Precision.exponentBits : Precision → Nat | .binary32 => 8 | .binary64 => 11
def Precision.width (p : Precision) := 1 + p.exponentBits + p.fractionBits
def Precision.bias (p : Precision) : Int := Int.ofNat (2^(p.exponentBits-1) - 1)
def Precision.unit (p : Precision) : Nat := 2^p.fractionBits
def Precision.special (p : Precision) : Nat := 2^p.exponentBits - 1
abbrev Raw (p : Precision) := BitVec p.width

inductive Number where
  | finite (negative : Bool) (significand : Nat) (scale : Int)
  | infinity (negative : Bool)
  | nan (negative quiet : Bool) (fraction : Nat)
  deriving Repr

private def fields (p : Precision) (negative : Bool) (exponent fraction : Nat) : Raw p :=
  BitVec.ofNat p.width ((if negative then 2^(p.width-1) else 0) + exponent*p.unit + fraction)

def decode (p : Precision) (raw : Raw p) : Number :=
  let n := raw.toNat
  let negative := decide (2^(p.width-1) ≤ n)
  let exponent := (n / p.unit) % (2^p.exponentBits)
  let fraction := n % p.unit
  if exponent == p.special then
    if fraction == 0 then .infinity negative
    else .nan negative (decide (p.unit/2 ≤ fraction)) fraction
  else if exponent == 0 then .finite negative fraction (1 - p.bias - p.fractionBits)
  else .finite negative (p.unit + fraction) (Int.ofNat exponent - p.bias - p.fractionBits)

def zero (p : Precision) (negative : Bool) : Raw p := fields p negative 0 0
def infinity (p : Precision) (negative : Bool) : Raw p := fields p negative p.special 0
def quietNaN (p : Precision) : Raw p := fields p false p.special (p.unit/2)

/-- Exact floor(log2(n/d)) for positive integers. -/
private def logRatio (n d : Nat) : Int :=
  let k := Int.ofNat n.log2 - Int.ofNat d.log2
  let reaches := if 0 ≤ k then d * 2^k.toNat ≤ n else d ≤ n * 2^(-k).toNat
  if reaches then k else k-1

/-- Round (n/d) × 2^shift to the nearest integer. A tie chooses an even result. -/
def nearestEven (n d : Nat) (shift : Int) : Nat :=
  let a := n * 2^(max shift 0).toNat
  let b := d * 2^(max (-shift) 0).toNat
  let q := a/b
  let twice := 2*(a%b)
  if b < twice || (b == twice && q%2 == 1) then q+1 else q

private def pack (p : Precision) (negative : Bool) (n d : Nat) (scale : Int) : Raw p :=
  if n == 0 then zero p negative else
  let e := max (1-p.bias) (logRatio n d + scale)
  if p.bias < e then infinity p negative else
  let rounded := nearestEven n d (scale - e + p.fractionBits)
  if rounded < p.unit then fields p negative 0 rounded else
  let carry := 2*p.unit ≤ rounded
  let exponent := if carry then e+1 else e
  let significand := if carry then rounded/2 else rounded
  if p.bias < exponent then infinity p negative
  else fields p negative (exponent+p.bias).toNat (significand-p.unit)

private def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(Int.ofNat n) else Int.ofNat n

private def invalid : Number := .nan false true 0

private def sum : Number → Number → Number
  | .nan .., _ | _, .nan .. => invalid
  | .infinity s, .infinity t => if s == t then .infinity s else invalid
  | .infinity s, _ | _, .infinity s => .infinity s
  | .finite s a e, .finite t b f =>
    let common := min e f
    let z := signed s (a * 2^(e-common).toNat) + signed t (b * 2^(f-common).toNat)
    let negative := if z == 0 then s && t else decide (z < 0)
    .finite negative z.natAbs common

private def product : Number → Number → Number
  | .nan .., _ | _, .nan .. => invalid
  | .infinity _, .finite _ 0 _ | .finite _ 0 _, .infinity _ => invalid
  | .infinity s, .infinity t | .infinity s, .finite t .. | .finite s .., .infinity t =>
    .infinity (s != t)
  | .finite s a e, .finite t b f => .finite (s != t) (a*b) (e+f)

private def finish (p : Precision) : Number → Raw p
  | .nan .. => quietNaN p
  | .infinity s => infinity p s
  | .finite s n e => pack p s n 1 e

def negate (p : Precision) (a : Raw p) : Raw p :=
  a ^^^ BitVec.ofNat p.width (2^(p.width-1))

def add (p : Precision) (a b : Raw p) := finish p (sum (decode p a) (decode p b))
def sub (p : Precision) (a b : Raw p) := add p a (negate p b)
def mul (p : Precision) (a b : Raw p) := finish p (product (decode p a) (decode p b))

def div (p : Precision) (a b : Raw p) : Raw p :=
  match decode p a, decode p b with
  | .nan .., _ | _, .nan .. | .infinity _, .infinity _ | .finite _ 0 _, .finite _ 0 _ => quietNaN p
  | .infinity s, .finite t .. | .finite s .., .finite t 0 _ => infinity p (s != t)
  | .finite s .., .infinity t => zero p (s != t)
  | .finite s n e, .finite t d f => pack p (s != t) n d (e-f)

/-- There is one rounding after the exact product and exact addition. -/
def fma (p : Precision) (a b c : Raw p) :=
  finish p (sum (product (decode p a) (decode p b)) (decode p c))

/-- Scale the exact square to the output significand's grid before rounding.
    Every positive finite binary32/64 operand has a normal square root. -/
def sqrt (p : Precision) (a : Raw p) : Raw p :=
  match decode p a with
  | .finite sign 0 _ => zero p sign
  | .infinity false => infinity p false
  | .finite false n scale =>
    let exponent := (Int.ofNat n.log2 + scale) / 2
    let unitScale := exponent - p.fractionBits
    let radicand := n <<< (scale - 2 * unitScale).toNat
    pack p false (IntegerSqrt.nearest radicand) 1 unitScale
  | _ => quietNaN p

def convert (src dst : Precision) (a : Raw src) := finish dst (decode src a)
def ofWord (p : Precision) (a : UInt64) := pack p false a.toNat 1 0

/-- Moves and bit interchange use Raw unchanged. Arithmetic admits any quiet
    NaN when the reference result is NaN. All other bit patterns must agree. -/
def agrees (p : Precision) (reference actual : Raw p) : Bool :=
  match decode p reference, decode p actual with
  | .nan .., .nan _ true _ => true
  | .nan .., _ => false
  | _, _ => reference == actual

def Binary.apply (op : Binary) (p : Precision) (a b : Raw p) : Raw p := match op with
  | .add => IEEE.add p a b | .sub => IEEE.sub p a b | .mul => IEEE.mul p a b | .div => IEEE.div p a b

end Vive.IEEE
