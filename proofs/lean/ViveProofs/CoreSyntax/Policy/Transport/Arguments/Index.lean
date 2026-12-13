-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Inputs
import ViveProofs.CoreSyntax.Policy.Transport.Choice

/-! Per-position interpretation of the complete typed argument list.
    The same frame resolves the names of all selected operands. -/
namespace ViveProofs.CoreSyntax.Policy.Transport
open Vive.Core Check
open Arguments (Input Index Projection)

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
    ∀ (pos : Nat) word, c.inputs[pos]? = some word → ∃ formal name operand actual,
      c.decl.args[pos]? = some formal ∧ ops[pos]? = some operand ∧
      Input p.records d ln c.decl (word,formal) name ∧ Index frame (name,pos) operand ∧
      c.actuals[pos]? = some actual ∧ Projection operand actual := by
  obtain ⟨ns,frame,ops,spelling,read,infer,issued⟩ := c.wiring
  refine ⟨frame,ops,infer,fun i word hit => ?_⟩
  have valid := (List.getElem?_eq_some_iff.mp hit).1
  rw [←c.arity,c.arguments.1] at valid
  have src := getElem?_pos c.decl.args i valid
  obtain ⟨name,at_,inp⟩ := position spelling (zip hit src)
  obtain ⟨op,where_,idx⟩ := position read (number at_)
  obtain ⟨a,atCall,projected⟩ := position issued (number (zip where_ src))
  exact ⟨_,name,op,a,src,where_,inp,idx,atCall,projected⟩

/-- A projection at the same formal position and with the same bounds
    in the source frame and the prepared call. A loan can change slots. -/
def Choice.SourceWindow (c : Choice p scope methods d ln inv) (w : CallWindow) :=
  ∃ frame word formal name slot actual,
    c.inputs[w.position]? = some word ∧ c.decl.args[w.position]? = some formal ∧
    c.actuals[w.position]? = some (actual,some w) ∧
    Input p.records d ln c.decl (word,formal) (some name) ∧
    ∃ raw, (OperandScope.ofProc frame).callActual name w.position = .ok (slot,some raw) ∧
      w = {raw with stride := w.stride}

theorem Choice.window (c : Choice p scope methods d ln inv) (mem : w ∈ c.actuals.filterMap Prod.snd) :
    c.SourceWindow w := by
  unfold SourceWindow
  obtain ⟨⟨j,win⟩,here,h⟩ := List.mem_filterMap.mp mem
  change win = some w at h
  subst win
  obtain ⟨pos,found⟩ := List.getElem?_of_mem here
  have within := (List.getElem?_eq_some_iff.mp found).1
  rw [c.arity] at within
  have word := getElem?_pos c.inputs pos within
  obtain ⟨frame,_,_,entries⟩ := c.positions
  obtain ⟨_,_,_,a,formal,_,source,read,at_,projected⟩ := entries _ _ word
  rw [found] at at_
  cases Option.some.inj at_
  generalize e : (j,some w) = actual at projected
  cases projected with
  | whole => cases e
  | carry =>
    have eq := (Prod.mk.inj e).2.symm
    obtain ⟨raw,window,rfl⟩ := Option.map_eq_some.mp eq
    subst_vars
    cases read with
    | slot hit =>
      have at_ := (CallTyping.actual hit).2 _ rfl
      simp only [at_] at found ⊢
      exact ⟨frame,_,_,_,_,j,word,formal,found,source,raw,hit,by simp only [at_]⟩

end ViveProofs.CoreSyntax.Policy.Transport
