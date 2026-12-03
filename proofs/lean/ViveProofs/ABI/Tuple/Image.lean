-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Tuple.Ranges
import ViveProofs.Renderer.Expressions
import Vive.Compiler.ValueABI.Scalar

/-! Validate the expected shape and preflight tests of one complete
public C function. -/
namespace ViveProofs.ABI.Tuple
open Vive.C.Scalar
open Vive.Compiler.ValueABI (Words)

export Vive.Compiler.ValueABI.Rendered (Shape Image inspect)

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
