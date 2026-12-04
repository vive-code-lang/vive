-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Expressions.Behavior.Spec

/-! A functional provider fixes each native response and the
    resulting state. Retaining the receipt of one transition
    therefore fixes its mark. Infinite runs started together
    have one common ordered receipt sequence. -/
namespace ViveProofs.Expressions.Behavior
open Vive.Core Reference Vive.Compiler.Correspondence
open Lexical.SmallStep.Requested (Watcher Pending)
open Region.Reference (World)
open History (Journal Receipt)

variable {o : Provider.Oracle σ}

theorem fixed (h : Provider.Functional o) : Provider.Functional (logging o) := by
  intro _ _ _ _ _ _ _ _ x y
  obtain ⟨rfl,eq⟩ := h x.1 y.1
  exact ⟨rfl,Prod.ext eq (by rw [x.2,y.2,eq])⟩

variable {m : History.Process α}

private theorem issued (s : m.labelled o x e y) :
    History.next m.rule (logging o) (x.1,x.2,[]) (y.1,y.2,e.toList) := by
  obtain ⟨call,seen,expected,rfl⟩ := s
  apply m.decompose.mpr
  refine ⟨call,seen,?_⟩
  cases call with
  | none => exact Prod.ext expected rfl
  | some c => exact ⟨expected,rfl⟩

private theorem identical (f : Provider.Functional o) (s : m.labelled o x e y) (t : m.labelled o x d z) :
    y = z ∧ e = d := by
  have same := m.unique (logging o) (fixed (o := o) f) (issued s) (issued t)
  have es : e.toList = d.toList := congrArg (fun s => s.2.2) same
  refine ⟨congrArg (fun s => (s.1,s.2.1)) same,?_⟩
  rcases e with _|e <;> rcases d with _|d <;> simp_all

theorem unique_history (f : Provider.Functional o) (a : m.history o c h left) (b : m.history o c h right) :
    left = right := by
  obtain ⟨r,hr⟩ := a
  obtain ⟨s,hs⟩ := b
  have both (i) (k : r.state i = s.state i) : r.state (i+1) = s.state (i+1) ∧ r.marks i = s.marks i := by
    have step := r.move i
    rw [k] at step
    exact identical (o := o) f step (s.move i)
  have eq (i : Nat) : r.state i = s.state i := by
    induction i with
    | zero => exact r.start.trans s.start.symm
    | succ i ih => exact (both i ih).1
  have trace : r.marks = s.marks := funext fun i => (both i (eq i)).2
  rw [trace] at hr
  exact hr.unique hs

end ViveProofs.Expressions.Behavior
