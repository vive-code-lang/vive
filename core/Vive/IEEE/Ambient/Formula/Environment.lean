-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Ambient.Formula.Program
import Vive.IEEE.Ambient.Half

/-!
# Values and requests in an ambient formula

A numeric subexpression retains the selected floating precision.
Predicates and integer-valued library results have separate types.
Library requests name the exact scalar operation and its operands,
including a mathematical signed exponent for ldexp and scalbn.
The environment supplies numerical and library responses under
the selected evaluation style. Its state may include sticky flags,
errno, and other observations of the target library.
-/

namespace Vive.IEEE.Ambient.Formula

inductive Value (p : Precision) where
  | number (v : Raw p)
  | predicate (b : Bool)
  | integer (n : UInt64)
  deriving Repr

def Value.wire : Value p → UInt64
  | .number x => wordBits x
  | .predicate b => if b then 1 else 0
  | .integer x => x

def Value.kind : Value p → FormulaResult
  | .number _ => .number
  | .predicate _ => .predicate
  | .integer _ => .integer

def Value.number? : Value p → Option (Raw p)
  | .number x => some x
  | _ => none

def Value.truth? : Value p → Option Bool
  | .predicate x => some x
  | _ => none

inductive Math (p : Precision) where
  | unary (fn : Fin unaryMath.size) (x : Raw p)
  | binary (fn : Fin binaryMath.size) (x y : Raw p)
  | exponent (fn : Fin exponentMath.size) (x : Raw p) (power : Int)
  | integer (fn : Fin integerMath.size) (x : Raw p)
  deriving Repr

def Math.symbol (p : Precision) : Math p → String
  | .unary fn _ => mathSymbol unaryMath[fn] p
  | .binary fn .. => mathSymbol binaryMath[fn] p
  | .exponent fn .. => mathSymbol exponentMath[fn] p
  | .integer fn _ => mathSymbol integerMath[fn] p

def Math.kind : Math p → FormulaResult
  | .integer .. => .integer
  | _ => .number

structure Host (σ : Type) where
  numeric : Style → Environment σ
  library : Style → (p : Precision) → Math p → σ → Value p → σ → Prop
  contract : Style → Bool
  binary16 : Half.Backend σ := none

structure Context (σ : Type) where
  host : Host σ
  style : Style
  inputs : List Input

def Input.number? (p : Precision) : Input → Option (Raw p)
  | .number q x => if h : q = p then some (h ▸ x) else none
  | _ => none

def Input.exponent? : Input → Option Int
  | .integer .i32 v => some v
  | _ => none

def Input.conversion (p : Precision) : Input → Event
  | .number q x => .convert q p x
  | .integer kind n => .fromInt p kind n

end Vive.IEEE.Ambient.Formula
