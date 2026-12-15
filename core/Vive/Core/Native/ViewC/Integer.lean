-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Control
import Vive.Core.Native.ScalarC.Plain
import Vive.Core.Native.ViewC.Rules

/-! Typed integer expressions and checked interval conversions in byte workers. -/
namespace Vive.Core.Native.ViewC.Integer
open C.Views (Vars Block)
open C.Scalar (Expr Place)

abbrev convert (src dst : IntRep) (x : Expr) := Expr.cast (.fixed dst) (.cast (.fixed src) x)
abbrev domain (op : IntOp) := (Native.Integer.CheckedPlan.mk op.src op.dst .none .convert).sourceDomain
abbrev interval (op : IntOp) (x : Expr) := Native.Integer.boundChecks true Expr.orElse
  (Native.ScalarC.boundTests (domain op) (.cast (.fixed op.src) x))

def operand (vars : Vars) (r : IntRep) : Arg → Expr → Prop
  | .lit w,e => e = .literal .u64 w.toNat
  | .reg i,.load (.outer p) =>
    C.Views.number? vars p = some i ∨ C.Views.fixed? vars p = some i ∧ C.Views.repAt vars i = r
  | _,_ => False

instance : Decidable (operand vars r a e) := by unfold operand; split <;> infer_instance

def target (vars : Vars) (r : IntRep) (p : Place) (i : Nat) :=
  operand vars r (.reg i) (.load (.outer p)) ∧ (C.Views.word32 vars i → r = ⟨false,.u32⟩)

instance : Decidable (target vars r p i) := by unfold target; infer_instance

private instance (fn : IntFn) : Decidable (fn = .bits ∨ fn = .set) :=
  decidable_of_iff (fn matches .bits | .set) (by cases fn <;> simp)

private instance (fn : IntFn) : Decidable (fn = .cast) :=
  decidable_of_iff (fn matches .cast) (by cases fn <;> simp)

private def expression (vars : Vars) : Arg → Option Expr
  | .lit v => some (.literal .u64 v.toNat)
  | .reg i => vars[i]?.map fun v => .load (.outer v.place)

/-- An uncast expression uses the assignment's physical type for the final conversion. -/
abbrev Plain (vars : Vars) (op : IntOp) (a b : Arg) (d : Nat) (p : Place) (x y e : Expr) :=
  op.src = op.dst.rep ∧ ScalarC.Plain.expression? op x y = some e ∧
  operand vars op.src a x ∧ operand vars op.rightRep b y ∧ target vars op.dst.rep p d ∧
  (C.Views.number? vars p = some d → C.Views.word32 vars d ∨ op.dst.rep = IntDomain.word.rep)

inductive Site (w : C.Views.Worker) (op : IntOp) (a b : Arg) (d yes no : Nat) : Block → Prop where
  | bits (fn : op.fn = .bits ∨ op.fn = .set) (arg : operand w.vars op.src a x)
      (dst : target w.vars op.dst.rep p d) : Site w op a b d yes no (.assign p (convert op.src op.dst.rep x) (C.label yes))
  | plain (ok : Plain w.vars op a b d p x y e) :
      Site w op a b d yes no (.assign p e (C.label yes))
  | interval (fn : op.fn = .cast) (word : op.dst.rep = IntDomain.word.rep) (range : (domain op).lo ≤ (domain op).hi)
      (dst : C.Views.word? w.vars g.dst = some d) (arg : operand w.vars op.src a x)
      (guarded : interval op x = [g.condition]) (rhs : g.expr = convert op.src op.dst.rep x)
      (take : C.Views.Control.Attached w g.finish yes) (pass : C.Views.Control.Attached w g.refusal no) :
      Site w op a b d yes no (.calculation (.guarded g))

def inspect (w : C.Views.Worker) (op : IntOp) (a b : Arg) (d y n : Nat) :
    (block : Block) → Option (PLift (Site w op a b d y n block))
  | .assign p (.cast t (.cast r x)) next => do
    if h : t = .fixed op.dst.rep ∧ r = .fixed op.src ∧ next = C.label y ∧
        (op.fn = .bits ∨ op.fn = .set) ∧ operand w.vars op.src a x ∧ target w.vars op.dst.rep p d then
      return ⟨by obtain ⟨rfl,rfl,rfl,fn,arg,dst⟩ := h; exact .bits fn arg dst⟩
    none
  | .assign p e next => do
    let x ← expression w.vars a
    let z ← expression w.vars b
    if h : next = C.label y ∧ Plain w.vars op a b d p x z e then
      return ⟨by obtain ⟨rfl,ok⟩ := h; exact .plain ok⟩
    none
  | .calculation (.guarded g) => do
    let .cast _ (.cast _ x) := g.expr | none
    if h : op.fn = .cast ∧ op.dst.rep = IntDomain.word.rep ∧ (domain op).lo ≤ (domain op).hi ∧
        C.Views.word? w.vars g.dst = some d ∧ operand w.vars op.src a x ∧
        interval op x = [g.condition] ∧ g.expr = convert op.src op.dst.rep x ∧
        C.Views.Control.Attached w g.finish y ∧ C.Views.Control.Attached w g.refusal n then
      return ⟨by obtain ⟨fn,word,range,dst,arg,test_,rhs,yes,no⟩ := h; exact .interval fn word range dst arg test_ rhs yes no⟩
    none
  | _ => none

end Vive.Core.Native.ViewC.Integer
