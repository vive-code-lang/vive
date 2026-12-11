-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Execution
import Vive.IEEE.Bits

/-!
# Strict floating arithmetic in an emitted C block

Integer loads, C integer operators, conditions, casts and stores use
the scalar C model. The typed bitcast helpers transport the unsigned
representation between those integer objects and float or double. A
calculation requests one floating operation at its declared precision.
`Platform` supplies its result bits. Keeping this interface explicit
lets a compiler theorem state the required IEEE rounding and NaN rule.

The observations are the control label and physical store. The model
assumes ordinary scalar storage and IEEE bitcasts at the helper
boundary. Numeric results are considered in the strict floating
environment with contraction disabled for primitive binary operators.
-/

namespace Vive.C.Floating

open IEEE (Precision Raw)
open Scalar (CType Expr Place Lookup Address Store State Exit)

abbrev uint32 : CType := .fixed ⟨false, .u32⟩

def carrier : Precision → CType
  | .binary32 => uint32
  | .binary64 => .u64

/-- One arithmetic operation after reading the operands from C storage.
    The two square-root macro families can select different functions. -/
inductive Invocation (p : Precision) (method : Type := Bool) where
  | ofInt (n : Int)
  | convert (src : Precision) (x : Raw src)
  | sqrt (selector : method) (x : Raw p)
  | binary (op : IEEE.Binary) (x y : Raw p)
  | fma (x y z : Raw p)

abbrev Platform := (p : Precision) → Invocation p → Raw p

/-- A floating expression inside the result bitcast. Its operands are
    C integer expressions inside the corresponding input bitcasts. -/
inductive Calculation where
  | ofInt (x : Expr)
  | convert (src : Precision) (x : Expr)
  | sqrt (inDomain : Bool) (x : Expr)
  | binary (op : Scalar.Binary) (x y : Expr)
  | fma (x y z : Expr)
  deriving DecidableEq, Repr

def floatingOp? : Scalar.Binary → Option IEEE.Binary
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .div => some .div
  | _ => none

def readBits (get : Lookup) (p : Precision) (x : Expr) : Option (Raw p) := do
  return BitVec.ofInt p.width (← x.eval get).val

def Calculation.request (get : Lookup) (p : Precision) : Calculation → Option (Invocation p)
  | .ofInt x => do return .ofInt (← x.eval get).val
  | .convert q x => do return .convert q (← readBits get q x)
  | .sqrt domain x => do return .sqrt domain (← readBits get p x)
  | .binary op x y => do return .binary (← floatingOp? op) (← readBits get p x) (← readBits get p y)
  | .fma x y z => do return .fma (← readBits get p x) (← readBits get p y) (← readBits get p z)

inductive Formula where
  | integer (expr : Expr)
  | bits (p : Precision) (calc_ : Calculation)
  deriving DecidableEq, Repr

def Formula.eval (host : Platform) (get : Lookup) : Formula → Option Scalar.Number
  | .integer e => e.eval get
  | .bits p operation => do
    let call ← operation.request get p
    return ⟨carrier p, (host p call).toNat⟩

structure Fragment where
  branch : Option (Expr × String)
  dst : Place
  rhs : Formula
  next : String
  deriving DecidableEq, Repr

def redirect (get : Lookup) : Option (Expr × String) → Option (Option String)
  | none => some none
  | some (test, label) => do
    let condition ← test.eval get
    return if condition.val = 0 then none else some label

/-- The conditional jump, when taken, precedes evaluation of the RHS.
    Otherwise the assignment converts the resulting bits to the C
    destination type and control transfers to the final label. -/
def Fragment.exec (block : Fragment) (host : Platform) (addr : Address) (store : Store) : Option Exit := do
  let s := State.enter [] store
  let get := s.lookup addr
  if let some label ← redirect get block.branch then return ⟨label, store⟩
  let v ← block.rhs.eval host get
  let after ← s.write addr (.outer block.dst) v.val
  return ⟨block.next, after.store⟩

end Vive.C.Floating
