-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Read

/-! Stored and computed numeric values must lie within the chosen
    nominal interval. A literal in an operand must fit its signed
    or unsigned carrier. The selected domain replaces the rigid
    binder at each typed site. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (fitsCarrier)

def InRange (g : View) (d : NumericDomain) (key : Key) (v : Option Int) (check : Bool) :=
  check = true ∨ key ∈ g.stored →
    ∀ n, v = some n → ∀ ty, g.typeAt key = some ty → ∀ interval, g.domain d ty = some interval →
      interval.lower ≤ n ∧ n ≤ interval.upper

def store (g : View) (e : Expr) (v : Option Int) (check : Bool := false) : Condition (Option Int) :=
  ⟨v,fun d => InRange g d e.site.key v check⟩

def negative (g : View) (ty : Ty) (n : Int) :=
  (g.binder == some ty && n < 0) || (g.types.domain ty).any (·.lower < 0)

def fits (signed : Bool) (n : Int) := if signed then -(2^63) ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n < 2^64

def Permit (g : View) (ty : Ty) (n : Int) (d : NumericDomain) :=
  ty ≠ .named "Bool" ∧ fits (negative g ty n) n ∧ (g.binder = some ty → fitsCarrier d n)

theorem rigid_permit {g : View} (binder : g.binder = some ty) (fresh : g.types.domain ty = none)
    (number : ty ≠ .named "Bool") (n : Int) (d : NumericDomain) :
    Permit g ty n d ↔ fitsCarrier d n := by
  simp only [Permit,negative,binder,beq_self_eq_true,Bool.true_and,fresh,Option.any_none,Bool.or_false,true_implies]
  refine ⟨fun h => h.2.2,fun ok => ⟨number,?_,ok⟩⟩
  change (if d.lower < 0 then -(2^63) ≤ n ∧ n < 2^63 else 0 ≤ n ∧ n ≤ 2^64-1) at ok
  unfold fits
  split at ok <;> split <;> simp_all <;> omega

def literal (g : View) (e : Expr) (n : Int) : Condition (Option Int) :=
  match g.typeAt e.site.key with
  | none => pure none
  | some ty => do
    Condition.test (Permit g ty n)
    store g e (some n)

theorem read_get (k : Constants → Constants.Fold α) (c : Constants) : (get >>= k) c = k c c := rfl

theorem updated {c : Constants} {key : Key} (hit : c.exprs[key]? = some info) (req : NumericRequirements) (value : Option Int) :
    view {c with needs := req,exprs := c.exprs.insert key {info with constant := value}} = view c := by
  unfold view
  simp only [View.mk.injEq,true_and]
  funext k
  by_cases h : key = k
  · subst k; simp [hit]
  · simp [Std.HashMap.getElem?_insert,h]

end ViveProofs.Inference.Package.Intervals.Folding
