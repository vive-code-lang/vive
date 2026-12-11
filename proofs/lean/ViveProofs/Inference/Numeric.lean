-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Operands

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

def NumericOperator (name : String) : Prop :=
  name ∈ ["+", "-", "*", "/", "%", "&", "|", "^", "+%", "-%", "*%", "<", "<=", ">", ">="]

def orders (name : String) := ["<", ">", "<=", ">="].contains name

def wraps (name : String) := ["+%", "-%", "*%"].contains name

/-- Arithmetic, bitwise and ordered comparisons require the same nominal
    operand type. Comparisons produce Bool. The explicit wrapping forms
    carry a second requirement for the full unsigned domain. -/
def binaryRule (op : Token) : Two :=
  fun path (left, right) ty ds =>
    left = right ∧ ty = (if orders op.text then boolTy else left) ∧
    ds = ⟨path, op.toSite, .numeric, left⟩ ::
      (if wraps op.text then [⟨path, op.toSite, .wrapping, left⟩] else [])

theorem orders_plain (op : String) (ordered : orders op) : wraps op = false := by
  simp [orders] at ordered
  rcases ordered with h | h | h | h <;> simp [wraps, h]

def numericResult (t : Token) (i : Var) : Solve Var := do
  if orders t.text then return ← note t.toSite (← fresh (some boolTy))
  if wraps t.text then require (.wrapping t.toSite i)
  note t.toSite i

def numericPair (t : Token) (x y : Var) : Solve Var := do
  unify t.toSite x y
  require (.numeric t.toSite x)
  numericResult t x

theorem generated_pair (token : Token) (left right : Expr) (op : NumericOperator token.text) :
    expression (.binary token left right) = (do
      let x ← expression left
      let y ← expression right
      numericPair token x y) := by
  have excluded (s : String) (h : s ∉ ["+", "-", "*", "/", "%", "&", "|", "^", "+%", "-%", "*%", "<", "<=", ">", ">="]) :
      (token.text == s) = false := by simp; exact fun e => h (e ▸ op)
  have notShift : IntegerOp.shift? token.text = none := by
    unfold IntegerOp.shift?
    split <;> simp_all [NumericOperator]
  rw [expression_none, expressionCore, binaryExpr.eq_def]
  simp only [excluded "&&" (by decide), excluded "||" (by decide), excluded "==" (by decide),
    excluded "!=" (by decide), notShift,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  rfl

def pairRead (i j : Var) (σ : Assignment) := (σ i, σ j)

theorem pair_read (hi : i < n) (hj : j < n) : Captures n (pairRead i j) :=
  fun _ _ same => Prod.ext (same _ hi) (same _ hj)

private def tail (t : Token) : Two :=
  fun path args ty ds =>
    ty = (if orders t.text then boolTy else args.1) ∧
      ds = if wraps t.text then [⟨path, t.toSite, .wrapping, args.1⟩] else []

private theorem result_defines (t : Token) (ok : Ready q) (hi : i < q.store.size) (hj : j < q.store.size) :
    Defines variableRead q (pairRead i j) (tail t q.path) (numericResult t i q) := by
  unfold numericResult
  by_cases ordered : orders t.text
  · simp [ordered]
    have made := fresh_defines (ctx := pairRead i j) (want := some boolTy) ok (by simpa using ok.boolean)
    exact (made.note t.toSite).congr (ctx' := pairRead i j) (spec' := tail t q.path) (by simp [Rule.anchor, tail, ordered, orders_plain _ ordered, eq_comm])
  · simp [ordered]
    by_cases add : wraps t.text
    · simp only [add, ↓reduceIte]
      have wrapped := demand_then_note .wrapping t.toSite ok hi Prod.fst (pairRead i j) (fun _ => rfl)
        (pair_read hi hj)
      exact wrapped.congr (by simp [tail, ordered, add])
    · simp only [add, ↓reduceIte]
      have scalar := note_var (ctx := pairRead i j) (pick := Prod.fst) ok hi (fun _ => rfl) t.toSite
      exact scalar.congr (by simp [tail, ordered, add, Rule.value])

def equalTypes (args : Ty × Ty) := args.1 = args.2

def firstDemand (path : String) (s : Site) (kind : Restriction) (args : Ty × Ty) : Demand :=
  ⟨path, s, kind, args.1⟩

theorem unify_then_require {after : Var → Solve Var} {spec : Two} (s : Site) (kind : Restriction)
    (cont : ∀ q i j, Ready q → i < q.store.size → j < q.store.size →
      Defines variableRead q (pairRead i j) (spec q.path) (after i q)) :
    GeneratesTwo (fun x y => do unify s x y; require (kind.test s x); after x)
      (fun path => Rule.guarded equalTypes (Rule.prepend (firstDemand path s kind) (spec path))) := by
  intro q i j ready hi hj
  have scope := pair_read hi hj
  have eq := equate_defines (site := s) (ctx := pairRead i j) (e := .equal i j)
    (predicate := equalTypes) ready ⟨hi, hj⟩ trivial (fun _ => Iff.rfl)
  apply Defines.guarded scope eq
  intro z cs step
  have lhs := Nat.lt_of_lt_of_le hi step.size
  have rhs := Nat.lt_of_lt_of_le hj step.size
  have check := requirement_defines (ctx := pairRead i j) (kind := kind) (site := s)
    step.ready lhs Prod.fst (fun _ => rfl)
  rw [← step.same.path]
  apply Defines.prepend (pair_read lhs rhs) check
  intro u _ next
  rw [← next.same.path]
  exact cont _ _ _ next.ready (Nat.lt_of_lt_of_le lhs next.size) (Nat.lt_of_lt_of_le rhs next.size)

theorem numeric_pair (op : Token) : GeneratesTwo (numericPair op) (binaryRule op) := by
  intro q i j ready hi hj
  have rule := unify_then_require (spec := tail op) op.toSite .numeric
    (fun _ _ _ => result_defines op) q i j ready hi hj
  exact rule.congr (by simp [binaryRule, Rule.guarded, equalTypes, Rule.prepend, firstDemand, tail, and_assoc, and_comm])

theorem numeric_generates {basis : Basis γ} (h : NumericOperator op.text) (lhs : Generates (expression a) l basis)
    (rhs : Generates (expression b) r basis) : Generates (expression (.binary op a b)) (l.binary r (binaryRule op)) basis := by
  rw [generated_pair op a b h]
  exact lhs.binary rhs (numeric_pair op)

end ViveProofs.Inference
