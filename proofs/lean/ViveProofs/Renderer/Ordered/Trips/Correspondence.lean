-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Trips.Endpoints
import ViveProofs.Renderer.Ordered.Trips.Reaching

/-! Reconcile the helper's word-valued intermediate states with
    the two guarded mathematical endpoints used by the optimizer. -/
namespace ViveProofs.Renderer.Ordered.Trips
open Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Trips
open Vive.Core.Loops.Counting
variable {p : CountParams} {start first limit k : UInt64}

open Vive.C.Scalar.Ordered.Runtime (shift?)
open Vive.Core.Loops (Trip)
variable {t : Trip}

structure Describes (p : CountParams) (t : Trip) : Prop where
  shift : t.phase = Runtime.signed p.negativePhase p.phase.toNat
  step : t.step = stride p
  test : t.relation = p.relation
  last : t.postTest = p.post

private theorem completed (nz : p.step ≠ 0) :
    admitted (complete start first p c) = some n ↔ ∃ k, c = some k ∧ ends start first p k.toNat n := by
  cases c
  · simp [complete,admitted]
  · simp [complete,finished nz]

private theorem obtained (nz : p.step ≠ 0) :
    admitted (Vive.C.Scalar.Ordered.Trips.result start limit p) = some n ↔
    ∃ first k, shift? start p.negativePhase p.phase = some first ∧
      firstFalse? p.relation first.toNat limit.toNat (stride p) = some k.toNat ∧ ends start first p (k:UInt64).toNat n := by
  unfold Vive.C.Scalar.Ordered.Trips.result
  cases shift? start p.negativePhase p.phase
  · simp [admitted]
  · simp [completed nz,candidate_iff nz]

private theorem coreResult (nz : p.step ≠ 0) (shape : Describes p t) :
    t.count? start.toNat limit.toNat = some n ↔
      let f := Runtime.move start p.negativePhase p.phase.toNat
      inWord f ∧ ∃ j, firstFalse? p.relation f limit.toNat (stride p) = some j ∧
        inWord (f + j * stride p) ∧ inWord ((start.toNat:Int) + (j + bit p.post : Nat) * stride p) ∧
        j + bit p.post = n := by
  simp [Trip.count?,guard,Option.bind_eq_some,shape.shift,shape.step,shape.test,shape.last,
    nonzero nz,start.toNat_lt_size,limit.toNat_lt_size,Runtime.move,bit,and_assoc]

private theorem represent (fit : inWord a = true) : ∃ f : UInt64, (f.toNat : Int) = a := by
  simp only [inWord,Bool.and_eq_true,decide_eq_true_eq] at fit
  have hi : a.toNat < 2^64 := by have := fit.2; change a < (2^64:Int) at this; omega
  refine ⟨a.toNat.toUInt64,?_⟩
  rw [UInt64.toNat_ofNat_of_lt' hi]
  omega

theorem result_iff (shape : Describes p t) (nz : p.step ≠ 0) :
    admitted (Vive.C.Scalar.Ordered.Trips.result start limit p) = some n ↔ t.count? start.toNat limit.toNat = some n := by
  rw [obtained nz,coreResult nz shape]
  constructor
  · rintro ⟨first,k,phase,switch,total,lower,upper⟩
    rw [←Runtime.move_exact.mp phase]
    have ok : inWord (first.toNat:Int) = true := by
      have := first.toNat_lt_size
      simp only [inWord,Bool.and_eq_true,decide_eq_true_eq]; omega
    subst n
    exact ⟨ok,k.toNat,switch,lower,upper,rfl⟩
  · rintro ⟨fit,j,switch,lower,upper,total⟩
    obtain ⟨first,phase⟩ := represent fit
    rw [←phase] at switch lower
    rw [total] at upper
    have ok : ends start first p j n := ⟨total.symm,lower,upper⟩
    refine ⟨first,j.toUInt64,Runtime.move_exact.mpr phase,?_⟩
    rw [UInt64.toNat_ofNat_of_lt' (fitsCount nz ok)]
    exact ⟨switch,ok⟩

end ViveProofs.Renderer.Ordered.Trips
