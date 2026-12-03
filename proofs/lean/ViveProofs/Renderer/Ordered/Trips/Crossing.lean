-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Runtime.Finish
import ViveProofs.Renderer.Ordered.Runtime.Space
import Vive.Core.Optimize.Loops.Iteration

/-! Each ordered test has a positive crossing distance on its live
    side. Count the strides reaching that distance in mathematical
    integers. The inclusive case can need one lap beyond the word range. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.Core.Loops.Counting
variable {p : CountParams} {start first limit k : UInt64}

def stride (p : CountParams) := Runtime.signed p.down p.step.toNat

theorem positive (nz : p.step ≠ 0) : 0 < p.step.toNat := by
  have : p.step.toNat ≠ 0 := by intro e; exact nz (UInt64.toNat_inj.mp e)
  omega

theorem nonzero (nz : p.step ≠ 0) : stride p ≠ 0 := by
  have := positive nz
  unfold stride Runtime.signed
  split <;> omega

def ordered (rev inc : Bool) : Vive.Core.IR.WordRelation :=
  if rev then (if inc then .atLeast else .greater) else (if inc then .atMost else .less)

private def gap (rev inc : Bool) (first limit : UInt64) :=
  (if rev then (first.toNat:Int)-limit.toNat else (limit.toNat:Int)-first.toNat) + if inc then 1 else 0

private def directed (rev : Bool) (p : CountParams) := if rev then -(stride p) else stride p

private theorem reduced (rev inc : Bool) :
    firstFalse? (ordered rev inc) first.toNat limit.toNat (stride p) =
      if live rev inc first limit then crossing? (gap rev inc first limit) (directed rev p) else some 0 := by
  cases rev <;> cases inc <;>
    simp [ordered,firstFalse?,active,live,Forward.cmp,Vive.Core.IR.Cmp.eval,gap,directed,
      UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] <;> split <;> split <;> first | rfl | omega

private theorem signedStep (rev : Bool) :
    directed rev p = if p.down = rev then (p.step.toNat:Int) else -(p.step.toNat:Int) := by
  unfold directed stride Runtime.signed
  cases rev <;> cases p.down <;> simp

private theorem numerator (entered : live rev inc first limit = true) :
    (quotient rev inc first limit p.step).toNat = ((gap rev inc first limit).toNat-1) / p.step.toNat := by
  have a := first.toNat_lt
  have b := limit.toNat_lt
  cases rev <;> cases inc <;>
    simp [live,Forward.cmp,Vive.Core.IR.Cmp.eval,UInt64.le_iff_toNat_le,UInt64.lt_iff_toNat_lt] at entered <;>
    simp only [gap,quotient,delta,Bool.false_eq_true,↓reduceIte,UInt64.toNat_div,UInt64.toNat_sub,
      show (1:UInt64).toNat = 1 by rfl] <;> congr 1 <;> omega

private theorem strict_small (enter : live rev false first limit = true) :
    quotient rev false first limit p.step ≠ Forward.maximum := by
  cases rev <;> exact Runtime.index_lt_max enter

theorem ordered_iff (nz : p.step ≠ 0) (rev inc : Bool) :
    comparison rev inc first limit p = some k ↔
    firstFalse? (ordered rev inc) first.toNat limit.toNat (stride p) = some k.toNat := by
  rw [reduced]
  unfold comparison
  by_cases enter : live rev inc first limit = true
  · simp only [if_pos enter,crossing?,signedStep,bne_iff_ne,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
    have pos := positive nz
    by_cases dir : p.down = rev
    · simp only [dir,ne_eq,not_true_eq_false,false_or,if_true,show 0 < (p.step.toNat:Int) by omega,
        show (p.step.toNat:Int).toNat = p.step.toNat by rfl,←numerator (p := p) enter]
      let q := quotient rev inc first limit p.step
      change (if inc = true ∧ q = Forward.maximum then none else some (q+1)) = some k ↔ some (q.toNat+1) = some k.toNat
      have bound := q.toNat_lt
      have final_ := k.toNat_lt
      have max := Runtime.maximum
      by_cases full : q = Forward.maximum
      · have enabled : inc = true := by
          cases inc
          · exact (strict_small enter full).elim
          · rfl
        simp only [if_pos (And.intro enabled full),Option.some.injEq]
        rw [full]
        constructor
        · intro e; cases e
        · intro e; omega
      · have ne : q.toNat ≠ Forward.maximum.toNat := by rwa [ne_eq,UInt64.toNat_inj]
        simp only [full,and_false,if_false,Option.some.injEq,←UInt64.toNat_inj,UInt64.toNat_add]
        change (q.toNat+1)%2^64 = k.toNat ↔ _
        rw [Nat.mod_eq_of_lt (by omega)]
    · simp [dir]; omega
  · simp only [if_neg enter,Option.some.injEq,←UInt64.toNat_inj]
    rfl

end ViveProofs.Renderer.Ordered.Trips
