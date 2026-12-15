-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Control
import Vive.Core.Native.ScalarC.Layout
import Vive.Core.Native.ScalarC.Plain
import Vive.Core.Native.ViewC.Rules

/-! Typed integer expressions and checked arithmetic in byte workers. -/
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

def Located (vars : Vars) (r : IntRep) (i : Nat) (p : Place) :=
  C.Views.index? vars p = some i ∧ vars[i]?.bind C.Views.Scoped.layout = some r
instance : Decidable (Located vars r i p) := by unfold Located; infer_instance

def fromSlot (vars : Vars) (r : IntRep) : Arg → Expr → Prop
  | .lit w,e => e = .literal .u64 w.toNat ∧ intWord (r.decode w) = w
  | .reg i,.load (.outer p) => Located vars r i p
  | _,_ => False
instance : Decidable (fromSlot vars r a e) := by unfold fromSlot; split <;> infer_instance

abbrev TypedSlots (vs : C.Views.Vars) (op : IntOp) (x y : Arg) (d : Nat) (a : ScalarC.Operands) :=
  fromSlot vs op.src x a.left ∧ fromSlot vs op.rightRep y a.right ∧
    Located vs op.dst.rep d a.dst ∧ ScalarC.Workers.ValidDomain op.dst

private def homes (vs : Vars) : ScalarC.Homes := ⟨fun i => vs[i]?.map (·.place),fun _ => false⟩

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
  | checked {body : C.Views.Scoped.Body} {args : ScalarC.Operands}
      (word : C.Views.scalar? w.vars body.dst = some d)
      (pass : C.Views.Control.Attached w body.code.next yes) (fail : C.Views.Control.Attached w body.refusal no)
      (full : TypedSlots w.vars op a b d args) (same : op.fn == .cast ∨ op.src = op.dst.rep)
      (sel : Native.Integer.checkedPlan? op = some plan) (code : body.code = ScalarC.block plan args body.code.next body.refusal) :
      Site w op a b d yes no (.calculation (.checked body))

def inspect (w : C.Views.Worker) (op : IntOp) (a b : Arg) (d y n : Nat) :
    (block : Block) → Option (PLift (Site w op a b d y n block))
  | .assign p (.cast t (.cast r x)) next => do
    if h : t = .fixed op.dst.rep ∧ r = .fixed op.src ∧ next = C.label y ∧
        (op.fn = .bits ∨ op.fn = .set) ∧ operand w.vars op.src a x ∧ target w.vars op.dst.rep p d then
      return ⟨by obtain ⟨rfl,rfl,rfl,fn,arg,dst⟩ := h; exact .bits fn arg dst⟩
    none
  | .assign p e next => do
    let x ← (homes w.vars).arg a
    let z ← (homes w.vars).arg b
    if h : next = C.label y ∧ Plain w.vars op a b d p x z e then
      return ⟨by obtain ⟨rfl,ok⟩ := h; exact .plain ok⟩
    none
  | .calculation (.checked body) => do
    let cert ← ScalarC.certify? (homes w.vars) op a b d body.code.next body.refusal (some body.code)
    if ok : C.Views.scalar? w.vars body.dst = some d ∧ C.Views.Control.Attached w body.code.next y ∧
        C.Views.Control.Attached w body.refusal n ∧ TypedSlots w.vars op a b d cert.args ∧
        (op.fn == .cast ∨ op.src = op.dst.rep) then
      return ⟨.checked ok.1 ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 cert.selected (Option.some.inj cert.parsed)⟩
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
