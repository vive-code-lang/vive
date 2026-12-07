-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Tuple

/-! Check one complete public C function against its declared arity,
expected input tests and the footprints of all destinations. -/
namespace Vive.Compiler.ValueABI.Rendered
open Vive.C.Scalar

def separations : List Nat → List RangeTest
  | [] => []
  | i::tail => tail.map (.apart i) ++ separations tail

/-- A word tuple wrapper validates all result extents before testing any pair. -/
def checks (is : List Nat) := is.map RangeTest.valid ++ separations is

def required (a : TupleAdapter) :=
  if a.byValue ∨ a.count = 1 then [] else checks (List.range a.count)

structure Shape (a : TupleAdapter) (symbol : String) (byValue : Bool) (n k : Nat) (tests : List Expr) : Prop where
  named : a.name = symbol
  resultStyle : a.byValue = byValue
  inputs : a.inputs.map Variable.ty = List.replicate n .u64
  outputs : a.count = k
  checks : a.checks = tests
  ranges : a.ranges = required a

structure Image (text symbol : String) (byValue : Bool) (n k : Nat) (tests : List Expr) where
  adapter : TupleAdapter
  parsed : Parser.Tuple.parse text = some adapter
  shape : Shape adapter symbol byValue n k tests

def checkShape (a : TupleAdapter) (symbol : String) (byValue : Bool) (n k : Nat) (tests : List Expr) :
    Option (PLift (Shape a symbol byValue n k tests)) :=
  if h : a.name = symbol ∧ a.byValue = byValue ∧ a.inputs.map Variable.ty = List.replicate n .u64 ∧
      a.count = k ∧ a.checks = tests ∧ a.ranges = required a then
    some ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
  else none

def inspect (text symbol : String) (byValue : Bool) (n k : Nat) (tests : List Expr := []) :
    Except String (Image text symbol byValue n k tests) :=
  match found : Parser.Tuple.parse text with
  | none => .error s!"{symbol}: expected a complete word tuple adapter"
  | some a =>
    match checkShape a symbol byValue n k tests with
    | some h => .ok ⟨a,found,h.down⟩
    | none => .error s!"{symbol}: inconsistent C parameters, tests or results"

end Vive.Compiler.ValueABI.Rendered
