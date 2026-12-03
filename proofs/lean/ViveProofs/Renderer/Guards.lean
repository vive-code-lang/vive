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

theorem checks_exec (hx : Eval (s.lookup addr) x (.fixed r) a) (hy : Eval (s.lookup addr) y (.fixed r) b)
    (ha : InRange r a) (hb : InRange r b) (valid : ValidCheck r g) :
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

private theorem test_exec {test : Int → Expr} {bad : Int → Bool} {bound : Option Int}
    (checks : ∀ n ∈ bound, Test (s.lookup addr) (test n) (bad n)) :
    execute addr (bound.map fun n => Action.branch (test n) no).toList k s =
      if bound.any bad then some ⟨no,s.store⟩ else k s := by
  cases bound with
  | none => rfl
  | some n => exact branch_exec (checks n rfl)

private theorem lower_range (h : Representable d) (b : bound ∈ Native.Integer.lowerTest? d) :
    InRange d.rep bound := by
  simp only [Native.Integer.lowerTest?] at b
  split at b
  · contradiction
  · have eq : bound = d.lo := (Option.some.inj b).symm
    rw [eq]
    exact ⟨h.1,Int.le_trans h.2.1 h.2.2⟩

private theorem upper_range (h : Representable d) (b : bound ∈ Native.Integer.upperTest? d) :
    InRange d.rep bound := by
  simp only [Native.Integer.upperTest?] at b
  split at b
  · contradiction
  · have eq : bound = d.hi := (Option.some.inj b).symm
    rw [eq]
    exact ⟨Int.le_trans h.1 h.2.1,h.2.2⟩

theorem refinements_exec (hd : Representable d) (fit : InRange d.rep n)
    (dstReady : Writable store addr dst d.rep) :
    execute addr (Native.ScalarC.refinements d no ++ [.assign (.outer dst) (.load temp)])
      (exitTo yes) (stage store d.rep n) =
      result store addr dst d.rep yes no (Compiler.finish d (.value n)) := by
  have get := stage_eval (addr := addr) (r := d.rep) (store := store) n
  have lower := fun bound (seen : bound ∈ Native.Integer.lowerTest? d) =>
    eval_lower get fit (lower_range hd seen)
  have upper := fun bound (seen : bound ∈ Native.Integer.upperTest? d) =>
    eval_upper get fit (upper_range hd seen)
  rw [Native.ScalarC.refinements, execute_append, execute_append, test_exec lower, test_exec upper,
    execute_cons, execute_nil, commit dstReady fit]
  simp only [Compiler.finish]
  cases (Native.Integer.lowerTest? d).any (n < ·) <;>
    cases (Native.Integer.upperTest? d).any (· < n) <;> rfl

end ViveProofs.Renderer
