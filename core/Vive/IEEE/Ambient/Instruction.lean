-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Integer

/-!
# Single ambient instructions

A word transports either a canonical integer or the exact bits of a
floating operand in its declared precision. Decoding at this boundary
performs no floating operation. Preflight gives refusal or an ordered
request to the floating environment. The truncation request includes
the necessarily representable result. Its native cast may affect
status. Other requests carry their mathematical operands and result
precision, retaining the distinctions among binary, fused, square
root, comparison and rounding to an integral value.
-/

namespace Vive.IEEE.Ambient

inductive Port where
  | word
  | fp (p : Precision)
  deriving DecidableEq, Repr, Inhabited

def Port.width : Port → Nat
  | .word => 64
  | .fp p => p.width

def Supplied : List Port → List UInt64 → Prop
  | [], [] => True
  | p::ps, x::xs => x.toNat < 2^p.width ∧ Supplied ps xs
  | _, _ => False

def bits (p : Precision) (x : UInt64) : Raw p := x.toBitVec.setWidth p.width

def wordBits {p : Precision} (x : Raw p) : UInt64 := UInt64.ofBitVec (x.setWidth 64)

inductive Instruction where
  | fromInt (dst : Precision) (src : IntKind)
  | convert (src dst : Precision)
  | binary (p : Precision) (op : Binary)
  | compare (p : Precision) (op : Comparison)
  | fma (p : Precision)
  | sqrt (p : Precision)
  | rint (p : Precision)
  | truncate (src : Precision) (dst : IntKind)
  deriving Repr

def Instruction.inputs : Instruction → List Port
  | .fromInt .. => [.word]
  | .convert p _ | .sqrt p | .rint p | .truncate p _ => [.fp p]
  | .binary p _ | .compare p _ => [.fp p, .fp p]
  | .fma p => [.fp p, .fp p, .fp p]

def Instruction.output : Instruction → Port
  | .fromInt p _ | .convert _ p | .binary p _ | .fma p | .sqrt p | .rint p => .fp p
  | .compare .. | .truncate .. => .word

inductive Event where
  | fromInt (p : Precision) (src : IntKind) (value : Int)
  | convert (src dst : Precision) (x : Raw src)
  | binary (p : Precision) (op : Binary) (x y : Raw p)
  | compare (p : Precision) (op : Comparison) (x y : Raw p)
  | fma (p : Precision) (x y z : Raw p)
  | sqrt (p : Precision) (x : Raw p)
  | rint (p : Precision) (x : Raw p)
  | truncate (p : Precision) (dst : IntKind) (x : Raw p) (result : UInt64)
  deriving Repr

def Event.output : Event → Port
  | .fromInt p .. | .convert _ p .. | .binary p .. | .fma p .. | .sqrt p .. | .rint p .. => .fp p
  | .compare .. | .truncate .. => .word

/-- The numerical result is represented in the declared carrier.
    Successful predicates are zero or one. A successful checked cast
    transports its mathematical integer. -/
def Event.returns (e : Event) (v : UInt64) : Prop :=
  match e with
  | .truncate _ _ _ result => v = result
  | .compare .. => v = 0 ∨ v = 1
  | _ => v.toNat < 2^e.output.width

inductive Action where
  | refuse
  | invoke (event : Event)
  deriving Repr

def Action.ofOption (event : α → Event) : Option α → Action
  | none => .refuse
  | some x => .invoke (event x)

structure Checks where
  fromInt : Precision → IntKind → UInt64 → Option Action
  truncate : (p : Precision) → IntKind → Raw p → Option Action

def Checks.specified : Checks where
  fromInt p k x := some (Action.ofOption (.fromInt p k) (k.operand? x))
  truncate p k x := some (Action.ofOption (.truncate p k x) (truncate? p k x))

def Instruction.prepareWith (checks : Checks) : Instruction → List UInt64 → Option Action
  | .fromInt p k, [x] => checks.fromInt p k x
  | .convert s t, [x] => some (.invoke (.convert s t (bits s x)))
  | .binary p op, [x,y] => some (.invoke (.binary p op (bits p x) (bits p y)))
  | .compare p op, [x,y] => some (.invoke (.compare p op (bits p x) (bits p y)))
  | .fma p, [x,y,z] => some (.invoke (.fma p (bits p x) (bits p y) (bits p z)))
  | .sqrt p, [x] => some (.invoke (.sqrt p (bits p x)))
  | .rint p, [x] => some (.invoke (.rint p (bits p x)))
  | .truncate p k, [x] => checks.truncate p k (bits p x)
  | _, _ => none

def Instruction.prepare := Instruction.prepareWith .specified

/-- The state may include rounding controls, sticky exceptions, and
    effects of target math functions. This relation describes their
    synchronous ordinary returns. -/
abbrev Environment (σ : Type) := Event → σ → UInt64 → σ → Prop

inductive Execute (env : Environment σ) (before : σ) : Action → Option UInt64 → σ → Prop where
  | refuse : Execute env before .refuse none before
  | invoke (call : env event before v after) (valid : event.returns v) :
      Execute env before (.invoke event) (some v) after

def Instruction.Exec (op : Instruction) (env : Environment σ) (inputs : List UInt64)
    (before : σ) (out : Option UInt64) (after : σ) :=
  Supplied op.inputs inputs ∧ ∃ action, op.prepare inputs = some action ∧ Execute env before action out after

end Vive.IEEE.Ambient
