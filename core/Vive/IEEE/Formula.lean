-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Math

/-! Floating expression trees and the operand and result kinds shared by Core and its native ABI. -/
namespace Vive.IEEE

/-- Each positional operand has one native scalar representation. -/
inductive InputKind where
  | fp (p : Precision) | i32 | u32 | i64 | u64
  deriving Repr, Inhabited, BEq

def InputKind.conversion? : String → Option InputKind
  | "from_i32" => some .i32 | "from_u32" => some .u32
  | "from_i64" => some .i64 | "from_u64" => some .u64
  | "from_f32" => some (.fp .binary32) | "from_f64" => some (.fp .binary64)
  | _ => none

inductive FormulaResult where | number | predicate | integer
  deriving BEq, Inhabited

inductive Logical where | conjunction | disjunction
  deriving Repr, Inhabited

def Logical.symbol : Logical → String
  | .conjunction => "&&" | .disjunction => "||"

/-- Arithmetic has the formula's precision. A conversion explicitly names
    the native type of an input before it participates in that arithmetic. -/
inductive Expression where
  | input (index : Nat)
  | convertInput (source : InputKind) (index : Nat)
  | bits (value : UInt64)
  | neg (arg : Expression)
  | math1 (fn : Fin unaryMath.size) (arg : Expression)
  | mathExponent (fn : Fin exponentMath.size) (arg : Expression) (exponent : Nat)
  | mathInteger (fn : Fin integerMath.size) (arg : Expression)
  | math2 (fn : Fin binaryMath.size) (lhs rhs : Expression)
  | binary (op : Binary) (lhs rhs : Expression)
  | compare (op : Comparison) (lhs rhs : Expression)
  | logical (op : Logical) (lhs rhs : Expression)
  | logicalNot (arg : Expression)
  | select (op : Comparison) (lhs rhs yes no : Expression)
  | conditional (condition yes no : Expression)
  deriving Repr, Inhabited

end Vive.IEEE
