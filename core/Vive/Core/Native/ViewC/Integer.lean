-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Control
import Vive.Core.Native.ScalarC.Checked
import Vive.Core.Native.ViewC.Rules

/-! Checked interval conversions and unconditional integer casts in byte workers. -/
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

inductive Site (w : C.Views.Worker) (op : IntOp) (a : Arg) (d yes no : Nat) : Block → Prop where
  | bits (fn : op.fn = .bits ∨ op.fn = .set) (arg : operand w.vars op.src a x)
      (dst : target w.vars op.dst.rep p d) : Site w op a d yes no (.assign p (convert op.src op.dst.rep x) (C.label yes))
  | interval (fn : op.fn = .cast) (word : op.dst.rep = IntDomain.word.rep) (range : (domain op).lo ≤ (domain op).hi)
      (dst : C.Views.word? w.vars g.dst = some d) (arg : operand w.vars op.src a x)
      (guarded : interval op x = [g.condition]) (rhs : g.expr = convert op.src op.dst.rep x)
      (take : C.Views.Control.Attached w g.finish yes) (pass : C.Views.Control.Attached w g.refusal no) :
      Site w op a d yes no (.calculation (.guarded g))

def inspect (w : C.Views.Worker) (op : IntOp) (a : Arg) (d y n : Nat) :
    (b : Block) → Option (PLift (Site w op a d y n b))
  | .assign p (.cast t (.cast r x)) next => do
    if h : t = .fixed op.dst.rep ∧ r = .fixed op.src ∧ next = C.label y ∧
        (op.fn = .bits ∨ op.fn = .set) ∧ operand w.vars op.src a x ∧ target w.vars op.dst.rep p d then
      return ⟨by obtain ⟨rfl,rfl,rfl,fn,arg,dst⟩ := h; exact .bits fn arg dst⟩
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
