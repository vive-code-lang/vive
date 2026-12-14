-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.State

/-! Native prechecks run before the computation. Domain tests compare
    the temporary as a signed 128-bit value before writing the result. -/

namespace ViveProofs.Renderer
open Vive.Core Arithmetic
open Vive.C.Scalar
variable {r : IntRep} {x y : Expr} {s : State} {addr : Address} {k : Continuation} {no : String}

def ValidCheck (r : IntRep) : Native.Integer.Precheck → Prop
  | .count limit => limit ≤ 64
  | .divisor (some n) => r.signed ∧ n = r.lower
  | _ => True

theorem checks_exec {g : Native.Integer.Precheck} (hx : Eval (s.lookup addr) x (.fixed r) a) (hy : Eval (s.lookup addr) y (.fixed (g.rightRep r)) b)
    (ha : InRange r a) (hb : InRange (g.rightRep r) b) (valid : ValidCheck r g) :
    execute addr (Native.ScalarC.checks g x y no) k s =
      if Compiler.rejects g a b then some ⟨no,s.store⟩ else k s := by
  cases g with
  | none => rfl
  | count limit =>
    exact branch_exec (eval_limit hy valid)
  | divisor min =>
    rw [Native.ScalarC.checks, execute_cons, branch_exec (eval_is_zero hy hb)]
    cases min with
    | none => simp [Compiler.rejects, execute_nil]
    | some n =>
      obtain ⟨signed,rfl⟩ := valid
      have h := eval_and (eval_is_min signed hx ha) (eval_is_neg_one signed hy hb)
      change (if b == 0 then _ else (Action.branch _ _).exec _ k s) = _
      rw [branch_exec h]
      simp only [Compiler.rejects, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.some.injEq]
      simp only [eq_comm (a := r.lower) (b := a)]
      by_cases zero : b = 0 <;> simp [zero]

def result (store : Store) (addr : Address) (dst : Place) (r : IntRep) (yes no : String) :
    Compiler.Outcome → Option Exit
  | .undefined => none
  | .refused => some ⟨no,store⟩
  | .value n => some ⟨yes,written store addr dst r n⟩

theorem result_outcome (ret : Option Int) :
    result store addr dst r yes no (Compiler.outcome ret) = some (finish store addr dst r yes no ret) := by
  cases ret <;> rfl

private theorem bounds_exec (lo : d.rep.lower ≤ d.lo) (hi : d.hi ≤ d.rep.upper)
    (hx : Eval (s.lookup addr) x (.fixed d.rep) a) (ha : InRange d.rep a) :
    execute addr (Native.ScalarC.refinements d no x beforeCast) k s =
      if d.lo ≤ a ∧ a ≤ d.hi then k s else some ⟨no,s.store⟩ := by
  unfold Native.ScalarC.refinements Native.ScalarC.boundTests
  by_cases empty : d.hi < d.lo
  · have bad : ¬ (d.lo ≤ a ∧ a ≤ d.hi) := by omega
    rw [if_pos empty,if_neg bad]
    cases beforeCast <;> rfl
  have low := eval_lower hx ha (show InRange d.rep d.lo from ⟨lo, by omega⟩)
  have high := eval_upper hx ha (show InRange d.rep d.hi from ⟨by omega, hi⟩)
  have both := eval_or low high
  unfold InRange at ha
  simp only [if_neg empty, Native.Integer.lowerTest?, Native.Integer.upperTest?, beq_iff_eq]
  by_cases lower : d.lo = d.rep.lower <;> by_cases upper : d.hi = d.rep.upper <;>
    cases beforeCast <;> simp only [lower, upper, ↓reduceIte, Option.map, Option.toList, List.nil_append, List.cons_append,
      Native.Integer.boundChecks, List.map_nil, List.map_cons,
      execute_cons, execute_nil, branch_exec low, branch_exec high, branch_exec both,
      Bool.or_eq_true, decide_eq_true_eq]
  all_goals repeat first | rfl | omega | split

theorem refinements_exec (hd : Representable d) (fit : InRange d.rep n)
    (dstReady : Writable store addr dst d.rep) :
    execute addr (Native.ScalarC.refinements d no ++ [.assign (.outer dst) (.load temp)])
      (exitTo yes) (stage store d.rep n) =
      result store addr dst d.rep yes no (Compiler.finish d (.value n)) := by
  have get := stage_eval (addr := addr) (r := d.rep) (store := store) n
  rw [execute_append,bounds_exec hd.1 hd.2.2 get fit,Compiler.finish_value fit]
  unfold checked
  by_cases ok : d.lo ≤ n ∧ n ≤ d.hi
  · rw [if_pos ok,if_pos ok,execute_cons,execute_nil,commit dstReady fit]
    rfl
  · rw [if_neg ok,if_neg ok]
    rfl

/-- Intersecting with the representation preserves which source values the destination admits. -/
theorem source_tests (p : Native.Integer.CheckedPlan)
    (hx : Eval (s.lookup addr) x (.fixed p.src) a) (ha : InRange p.src a) :
    execute addr (Native.ScalarC.refinements p.sourceDomain no x true) k s =
      if p.dst.lo ≤ a ∧ a ≤ p.dst.hi then k s else some ⟨no,s.store⟩ := by
  have cover : p.sourceDomain.lo ≤ a ∧ a ≤ p.sourceDomain.hi ↔ p.dst.lo ≤ a ∧ a ≤ p.dst.hi := by
    simp only [Native.Integer.CheckedPlan.sourceDomain]
    unfold InRange at ha
    omega
  rw [bounds_exec (d := p.sourceDomain) (Int.le_max_left ..) (Int.min_le_left ..) hx ha]
  simp only [cover]

end ViveProofs.Renderer
