-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Instruction

/-!
# Ambient binary16 casts

A provider converts a typed bit vector and can change the caller's
floating environment. Each request includes its precision direction
and the strict or driver evaluation policy. The capability is common
to both directions. Absence of the capability or a widening operand
outside [0, 65535] causes refusal before any numerical effect.

The destination carries exactly 32 bits after widening and 16 bits
after narrowing. A narrow result is returned through a 64-bit word.
The interface represents NaNs, signed zero and infinities through
their original encodings.
-/

namespace Vive.IEEE.Ambient.Half

inductive Policy where
  | strict | driver
  deriving Repr, DecidableEq

inductive Cast where
  | widen (policy : Policy)
  | narrow (policy : Policy)
  deriving Repr, DecidableEq

namespace Cast

def policy : Cast → Policy
  | .widen m | .narrow m => m

def inputs : Cast → List Port
  | .widen _ => [.word]
  | .narrow _ => [.fp .binary32]

def outputs : Cast → List Port
  | .widen _ => [.fp .binary32]
  | .narrow _ => [.word]

def src : Cast → Nat | .widen _ => 16 | .narrow _ => 32
def dst : Cast → Nat | .widen _ => 32 | .narrow _ => 16

def accepts (c : Cast) (x : UInt64) : Bool :=
  match c with
  | .widen _ => x.toNat < 2^16
  | .narrow _ => true

end Cast

abbrev Convert (σ : Type) := (c : Cast) → BitVec c.src → σ → BitVec c.dst → σ → Prop

abbrev Backend (σ : Type) := Option (Convert σ)

def refused (before : σ) (ys : Option (List UInt64)) (after : σ) := ys = none ∧ after = before

def Cast.effect (op : Cast) (backend : Backend σ) (admit : Bool) (x : UInt64)
    (before : σ) (ys : Option (List UInt64)) (after : σ) :=
  match backend with
  | none => refused before ys after
  | some call =>
    if admit then
      ∃ v, call op (BitVec.ofNat op.src x.toNat) before v after ∧ ys = some [v.toNat.toUInt64]
    else refused before ys after

def Cast.Exec (op : Cast) (backend : Backend σ) (xs : List UInt64) (before : σ)
    (ys : Option (List UInt64)) (after : σ) :=
  Supplied op.inputs xs ∧ op.effect backend (op.accepts (xs.headD 0)) (xs.headD 0) before ys after

end Vive.IEEE.Ambient.Half
