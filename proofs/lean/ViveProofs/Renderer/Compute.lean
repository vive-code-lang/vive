-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Guards

/-! Correspondence between a selected native computation and its C action. -/

namespace ViveProofs.Renderer
open Vive.Core Native Arithmetic
open Vive.C.Scalar
variable {store : Store} {addr : Address} {x y : Expr} {src dst : IntRep} {no : String}

def ValidOperand : Integer.Operand → Prop
  | .scale m => m < 64
  | _ => True

def ValidCompute (src : IntRep) : Integer.Stage → Prop
  | .overflow _ x y => ValidOperand x ∧ ValidOperand y
  | .shiftRight m => m < 64
  | .remainder true => src.signed
  | _ => True

theorem selected_valid (h : Integer.checkedPlan? op = some p) :
    p.src = op.src ∧ p.dst = op.dst ∧ ValidCheck p.src p.precheck ∧ ValidCompute p.src p.compute := by
  obtain ⟨fn,r,d⟩ := op
  have bits := (bits_bound r).1
  cases fn <;> simp only [Integer.checkedPlan?,Option.some.injEq] at h <;>
    first | contradiction | subst p
  all_goals simp [ValidCheck,ValidCompute,ValidOperand,bits]
  all_goals first | omega | cases s : r.signed <;> simp [s]

theorem selected_right (h : Integer.checkedPlan? op = some p) :
    p.rightRep = op.rightRep ∧ ((p.compute matches .quotient | .remainder _) → p.rightRep = p.src) := by
  obtain ⟨fn,r,d⟩ := op
  cases fn <;> simp only [Integer.checkedPlan?,Option.some.injEq] at h <;>
    first | contradiction | subst p
  all_goals exact ⟨rfl,by intro div; first | rfl | contradiction⟩

theorem operand_eval {get : Lookup} (hx : Eval get x tx a) (hy : Eval get y ty b) (h : ValidOperand arg) :
    ∃ t v, Eval get (ScalarC.operand arg x y) t v ∧ Compiler.operand arg a b = some v := by
  cases arg with
  | left => exact ⟨tx,a,hx,rfl⟩
  | right => exact ⟨ty,b,hy,rfl⟩
  | zero => exact ⟨_,0,eval_zero,rfl⟩
  | scale m => exact ⟨_,_,eval_scale hy h,plan_scale h⟩

theorem builtin_exact (f : Integer.Builtin) (a b : Int) :
    (ScalarC.builtin f).exact a b = Compiler.builtin f a b := by cases f <;> rfl

theorem computed_range (h : Compiler.compute c src dst a b = .value n) : InRange dst n := by
  cases c <;> simp only [Compiler.compute] at h
  case convert =>
    unfold Compiler.overflow at h
    split at h <;> first | contradiction | cases h; assumption
  case overflow =>
    split at h <;> try contradiction
    unfold Compiler.overflow at h
    split at h <;> first | contradiction | cases h; assumption
  case shiftRight | quotient =>
    split at h <;> first | contradiction | cases h; exact represent_range _ _
  case remainder =>
    split at h
    · cases h
      exact fits_zero (.fixed dst)
    · split at h <;> first | contradiction | cases h; exact represent_range _ _

variable {a b : Int} {k : Continuation}

theorem compute_exec (same : (c matches .quotient | .remainder _) → rhs = src)
    (valid : ValidCompute src c)
    (hx : Eval ((initial store dst).lookup addr) x (.fixed src) a)
    (hy : Eval ((initial store dst).lookup addr) y (.fixed rhs) b)
    (tx : TypeOf ((initial store dst).lookup addr) x (.fixed src))
    (ty : TypeOf ((initial store dst).lookup addr) y (.fixed rhs))
    (ha : InRange src a) (hb : InRange rhs b)
    (defined : Compiler.compute c src dst a b ≠ .undefined) :
    (ScalarC.compute c x y no).exec addr k (initial store dst) =
      thenStage store dst no k (Compiler.compute c src dst a b) := by
  cases c with
  | convert =>
    simp only [ScalarC.compute,Compiler.compute]
    rw [overflow_temp _ hx eval_zero]
    simp [Builtin.exact]
  | overflow f l r =>
    obtain ⟨_,_,left,u⟩ := operand_eval hx hy valid.1
    obtain ⟨_,_,right,v⟩ := operand_eval hx hy valid.2
    simp only [ScalarC.compute, Compiler.compute, u, v]
    rw [overflow_temp _ left right, builtin_exact]
  | shiftRight m =>
    have count : masked b m < src.bits := by
      apply Classical.byContradiction; intro bad
      exact defined (if_neg bad)
    simp only [Compiler.compute, ScalarC.compute, if_pos (show (intWord b).toNat &&& m < src.bits from count)]
    exact assign_temp (eval_shr hx hy valid count)
  | quotient =>
    have align := same rfl
    subst rhs
    have ok : b ≠ 0 ∧ InRange src (a.tdiv b) := by
      apply Classical.byContradiction; intro bad
      exact defined (if_neg bad)
    change _ = thenStage store dst no k (if b ≠ 0 ∧ InRange src (a.tdiv b) then _ else _)
    rw [if_pos ok]
    exact assign_temp (eval_div hx hy ha hb ok.1 ok.2)
  | remainder signed =>
    have align := same rfl
    subst rhs
    by_cases neg : signed && b == -1
    · obtain ⟨rfl,min⟩ := Bool.and_eq_true_iff.mp neg
      have minus := beq_iff_eq.mp min
      have value := eval_signed_rem valid hx hy tx ty ha hb (by omega)
      have eq : a.tmod b = 0 := by rw [minus,Int.tmod_neg,Int.tmod_one]
      rw [eq] at value
      have stored := assign_temp (k := k) value
      have fit : InRange dst 0 := fits_zero (.fixed dst)
      rw [represent_id _ _ fit] at stored
      simpa only [ScalarC.compute, Compiler.compute, neg, ↓reduceIte, thenStage] using stored
    · simp only [Compiler.compute, if_neg neg] at defined ⊢
      have ok : b ≠ 0 ∧ InRange src (a.tdiv b) := by
        apply Classical.byContradiction; intro bad
        exact defined (if_neg bad)
      rw [if_pos (show b ≠ 0 ∧ src.lower ≤ a.tdiv b ∧ a.tdiv b ≤ src.upper from ok)]
      cases signed with
      | false => exact assign_temp (eval_rem hx hy ha hb ok.1 ok.2)
      | true => exact assign_temp (eval_signed_rem valid hx hy tx ty ha hb ok.1)

end ViveProofs.Renderer
