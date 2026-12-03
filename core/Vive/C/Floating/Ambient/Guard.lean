-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Integer

/-!
# Integer guards in a numeric C adapter

Guard evaluation uses the incoming unsigned representation. The shifted
signed check uses unsigned addition modulo 2^64. The two intervals of
a truncation guard meet at the sign bit, including negative zero in
the lower part of the negative interval.
-/

namespace Vive.C.Floating.Ambient

open IEEE IEEE.Ambient

/-- The unsigned thresholds in the emitted conditional. -/
structure Interval where
  negative : Nat
  positive : Nat
  sign : Nat
  deriving DecidableEq, Repr

def Interval.rejects (g : Interval) (bits : Nat) : Bool :=
  bits ≥ g.negative || (bits ≥ g.positive && bits < g.sign)

def interval (p : Precision) (k : IntKind) : Interval :=
  let sign := 2 ^ (p.width - 1)
  let pos := p.integerLimit k.power
  let neg := if k.signed then pos + 2 ^ (p.fractionBits - k.power) else p.integerLimit 0
  ⟨sign + neg, pos, sign⟩

def narrowRejects (k : IntKind) (w : UInt64) : Bool :=
  match k with
  | .i32 => w + 0x80000000 > 0xffffffff
  | .u32 => w > 0xffffffff
  | .i64 | .u64 => false

def castInteger (k : IntKind) (w : UInt64) : Int :=
  match k with
  | .i32 => (w.toBitVec.setWidth 32).toInt
  | .u32 => (w.toBitVec.setWidth 32).toNat
  | .i64 => w.toBitVec.toInt
  | .u64 => w.toNat

end Vive.C.Floating.Ambient
