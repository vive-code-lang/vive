-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Ranges
import ViveProofs.Renderer.Expressions
import Vive.Compiler.ValueABI.Scalar

/-! Validate the expected shape and preflight tests of one complete
public C function. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Compiler.ValueABI (Words)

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

def inspect (text symbol : String) (byValue : Bool) (n k : Nat) (tests : List Expr := []) :
    Except String (Image text symbol byValue n k tests) :=
  match found : Parser.Tuple.parse text with
  | none => .error s!"{symbol}: expected a complete word tuple adapter"
  | some a =>
    if h : a.name = symbol ∧ a.byValue = byValue ∧ a.inputs.map Variable.ty = List.replicate n .u64 ∧
        a.count = k ∧ a.checks = tests ∧ a.ranges = required a then
      .ok ⟨a,found,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩
    else .error s!"{symbol}: inconsistent C parameters, tests or results"

def args (w : Words) (n : Nat) : List Int := (List.range n).map fun i => (w i).toNat

@[simp] theorem args_length (w : Words) (n : Nat) : (args w n).length = n := by simp [args]

theorem Shape.arity (h : Shape a name b n k tests) : a.inputs.length = n := by
  simpa using congrArg List.length h.inputs

theorem Shape.read (h : Shape a name b n k tests) (inside : i < n) :
    Renderer.Eval (a.lookup (args w n)) (.load (.temp i)) .u64 (w i).toNat := by
  have typed := congrArg (fun ts : List CType => ts[i]?) h.inputs
  simp only [List.getElem?_map,List.getElem?_replicate,inside,if_true] at typed
  obtain ⟨v,found,ty⟩ := Option.map_eq_some'.mp typed
  have got : (args w n)[i]? = some ((w i).toNat : Int) := by
    simp [args,inside,List.getElem_range]
  simp [Renderer.Eval,Expr.eval,TupleAdapter.lookup,ty,found,got]

theorem Shape.refused (h : Shape a name b n k tests) :
    a.refused caller = .returned false (if b then some (List.replicate k 0) else none) caller := by
  rw [← h.resultStyle, ← h.outputs]
  unfold TupleAdapter.refused TupleAdapter.byValue
  cases a.resultType <;> rfl

end ViveProofs.ABI.Tuple
