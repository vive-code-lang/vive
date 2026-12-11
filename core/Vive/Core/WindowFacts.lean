-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

/-! Roles, arithmetic and transfers for shrinking span windows. -/
namespace Vive.Core.Window
open IR (Arg)

structure Config where
  span : Nat
  base : Nat
  count : Nat
  probe : Nat
  header : Nat
  slots : Nat

/-- Roles refer to a single mathematical window picked at the last header.
    Its origin and size are witnesses, independent of subsequent writes. -/
inductive Role where
  | unknown | zero | length | base | count | half | upper | remaining
  deriving DecidableEq, Inhabited

structure Facts where
  tags : Array Role
  positive : Bool := false
  deriving DecidableEq, Inhabited

def empty (slots : Nat) : Facts := ⟨Array.replicate slots .unknown,false⟩

def role (f : Facts) : Arg → Role
  | .lit w => if w = 0 then .zero else .unknown
  | .reg i => f.tags[i]?.getD .unknown

def join (l r : Facts) : Facts :=
  ⟨l.tags.zipWith (fun a b => if a = b then b else .unknown) r.tags, l.positive && r.positive⟩

/-- Crossing into the header starts a new window. Each incoming edge must
    independently prove that the current base and count fit the span. -/
def Role.covered : Role → Role → Bool
  | .zero,.length | .base,.count | .base,.remaining | .upper,.remaining => true
  | _,_ => false

def Config.rebase (p : Config) (f : Facts) : Facts :=
  if Role.covered (role f (.reg p.base)) (role f (.reg p.count)) then
    let tags := Array.replicate f.tags.size Role.unknown
    ⟨(tags.setIfInBounds p.count .count).setIfInBounds p.base .base,false⟩
  else empty p.slots

inductive Expr where
  | copy (a : Arg)
  | half (a : Arg)
  | add (a b : Arg)
  | sub (a b : Arg)
  | choose (a b : Arg)
  | length
  | unknown
  deriving DecidableEq

def Role.isUpper : Role → Bool
  | .base | .upper => true
  | _ => false

def Expr.infer (f : Facts) : Expr → Role
  | .copy a => role f a
  | .half a => if role f a = .count then .half else .unknown
  | .add a b =>
    if (role f a = .base ∧ role f b = .half) ∨ (role f a = .half ∧ role f b = .base) then .upper else .unknown
  | .sub a b => if role f a = .count ∧ role f b = .half then .remaining else .unknown
  | .choose a b => if role f a = role f b then role f a
                    else if Role.isUpper (role f a) && Role.isUpper (role f b) then .upper else .unknown
  | .length => .length
  | .unknown => .unknown

inductive Action where
  | reset | keep | positive (arg : Arg) | write (dst : Nat) (expr : Expr)
  deriving DecidableEq

def Action.apply (slots : Nat) (f : Facts) : Action → Facts
  | .reset => empty slots
  | .keep => f
  | .positive a => { f with positive := f.positive || role f a == .count }
  | .write d e => { f with tags := f.tags.setIfInBounds d (e.infer f) }

end Vive.Core.Window
