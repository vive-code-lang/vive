-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Policy.Transport.Choice

/-! Per-position interpretation of the complete typed argument list.
    The same frame resolves the names of all selected operands. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check
open Arguments (Input Index)

private theorem position {i : Nat} (h : Types.Each rel xs ys) (src : xs[i]? = some a) :
    ∃ x, ys[i]? = some x ∧ rel a x := by
  induction h generalizing i with
  | nil => simp at src
  | cons r _ ih =>
    cases i with
    | zero => cases src; exact ⟨_,rfl,r⟩
    | succ j => exact ih (i:=j) src

private theorem zip {xs : List α} {ys : List β} {i : Nat} (x : xs[i]? = some a) (y : ys[i]? = some b) :
    (xs.zip ys)[i]? = some (a,b) := by
  simp [List.zip,List.getElem?_zipWith,x,y]

private theorem number {xs : List α} {i : Nat} (x : xs[i]? = some a) : xs.zipIdx[i]? = some (a,i) := by
  simp [List.getElem?_zipIdx,x]

theorem Choice.positions (c : Choice p scope methods d ln inv) : ∃ (frame : Proc) (ops : List Elaboration.Operand),
    callTypes c.decl (.ofProc frame) c.spelled (ops.map Elaboration.Operand.actual?) methods = .ok c.inferred ∧
    ∀ (pos : Nat) word, c.inputs[pos]? = some word → ∃ formal name operand,
      c.decl.args[pos]? = some formal ∧ ops[pos]? = some operand ∧
      Input p.records d ln c.decl (word,formal) name ∧ Index frame (name,pos) operand := by
  obtain ⟨ns,frame,ops,spelling,read,infer⟩ := c.wiring
  refine ⟨frame,ops,infer,fun i word hit => ?_⟩
  have valid := (List.getElem?_eq_some_iff.mp hit).1
  rw [←c.arity,c.arguments.1] at valid
  have src := getElem?_pos c.decl.args i valid
  obtain ⟨name,at_,inp⟩ := position spelling (zip hit src)
  obtain ⟨op,where_,idx⟩ := position read (number at_)
  exact ⟨_,name,op,src,where_,inp,idx⟩

end ViveProofs.CoreSyntax.Policy.Transport
