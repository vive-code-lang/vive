-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Formula.Effects

/-!
# Arithmetic contraction and evaluation of a formula

Each subexpression has a computation producing its value. A product
also exposes the computations of its factors. Under a contracting
policy an adjacent addition or subtraction can consume those factors
and its other operand in one fused request. Ordinary evaluation
remains a possible choice. A conditional selects one result arm
after its comparison; the inactive arm issues no request.

The formula model records these evaluation choices and the associated
sequence of numerical and library effects. The driver and library
provide their declared behavior under each policy.
-/

namespace Vive.IEEE.Ambient.Formula

abbrev Factors (σ : Type) (p : Precision) := Run σ (Raw p × Raw p)

structure Meaning (σ : Type) (p : Precision) where
  value : Evaluates σ p
  factors : Option (Factors σ p) := none

def plain (x : Evaluates σ p) : Meaning σ p := ⟨x,none⟩

def flipFactors (r : Factors σ p) : Factors σ p := do
  let (x,y) ← r
  return (negate p x,y)

def negative (x : Meaning σ p) : Meaning σ p := ⟨unaryMinus x.value, x.factors.map flipFactors⟩

def separate (ctx : Context σ) (op : Binary) (pair : Factors σ p) : Evaluates σ p := do
  let (x,y) ← pair
  numerical ctx p (.binary p op x y)

def fuse (ctx : Context σ) (product tail : Meaning σ p) (flipProduct flipTail : Bool) : Evaluates σ p := do
  let some pair := product.factors | Run.empty
  let ((x,y),z) ← Run.pair pair (number tail.value)
  let lhs := if flipProduct then negate p x else x
  let rhs := if flipTail then negate p z else z
  numerical ctx p (.fma p lhs y rhs)

def adding (ctx : Context σ) (ordinary : Evaluates σ p) (x y : Meaning σ p) (sub : Bool) :=
  if ctx.host.contract ctx.style then
    Run.union ordinary (Run.union (fuse ctx x y false sub) (fuse ctx y x sub false))
  else ordinary

def arithmetic (ctx : Context σ) (op : Binary) (x y : Meaning σ p) : Meaning σ p :=
  let pair := Run.pair (number x.value) (number y.value)
  let ordinary := separate ctx op pair
  match op with
  | .mul => ⟨ordinary,some pair⟩
  | .div => plain ordinary
  | .add => plain (adding ctx ordinary x y false)
  | .sub => plain (adding ctx ordinary x y true)

def meaning (ctx : Context σ) (p : Precision) : Expression → Meaning σ p
  | .input i => plain (argument ctx p i)
  | .convertInput k i => plain (convert ctx p k i)
  | .bits w => plain (pure (.number (bits p w)))
  | .neg a => negative (meaning ctx p a)
  | .math1 fn a => plain (math1 ctx fn (meaning ctx p a).value)
  | .mathInteger fn a => plain (mathInteger ctx fn (meaning ctx p a).value)
  | .mathExponent fn a i => plain (mathPower ctx fn (meaning ctx p a).value i)
  | .math2 fn a b => plain (math2 ctx fn (meaning ctx p a).value (meaning ctx p b).value)
  | .binary op a b => arithmetic ctx op (meaning ctx p a) (meaning ctx p b)
  | .compare op a b => plain (comparison ctx op (meaning ctx p a).value (meaning ctx p b).value)
  | .logical op a b => plain (logical op (meaning ctx p a).value (meaning ctx p b).value)
  | .logicalNot a => plain (logicalNot (meaning ctx p a).value)
  | .select op a b y n => plain (branch (comparison ctx op (meaning ctx p a).value (meaning ctx p b).value)
        (meaning ctx p y).value (meaning ctx p n).value)
  | .conditional c y n => plain (branch (meaning ctx p c).value (meaning ctx p y).value (meaning ctx p n).value)

def row (ctx : Context σ) (p : Precision) : List Expression → List FormulaResult → Run σ (List UInt64)
  | [], [] => pure []
  | t::ts, k::ks => do
    let value ← (meaning ctx p t).value
    if value.kind == k then return value.wire :: (← row ctx p ts ks) else Run.empty
  | _, _ => Run.empty

def perform (host : Host σ) (p : Program) : Option (List Input) → Run σ (Option (List UInt64))
  | none => pure none
  | some arguments => do return some (← row ⟨host,p.style,arguments⟩ p.precision p.terms p.results)

def Program.Exec (p : Program) (host : Host σ) (words : List UInt64) (before : σ) (out : Option (List UInt64)) (after : σ) :=
  Supplied p.inputs words ∧ perform host p (prepare p words) before out after

end Vive.IEEE.Ambient.Formula
