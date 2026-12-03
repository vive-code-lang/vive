-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Runtime.Publish

/-! Both forward cases use the same suffix. With zero phase the
headroom checked before the store agrees with the final comparison. -/
namespace ViveProofs.Renderer.Ordered.Runtime
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (WordAt TestAt)
variable {ctx : Bindings} {lo hi stride value : UInt64}

def ready (cap value : UInt64) : Option UInt64 := if value ≤ cap then some value else none

theorem finish (f : Frame ctx lo hi stride value) (nz : stride ≠ 0) :
    Body.result "count" ctx Expected.finish =
      some (.fromCount (ready (Forward.capacity lo stride) value)) := by
  rw [publication f nz]
  change some (Trips.published lo lo stride false false value) = _
  simp only [Trips.published,Trips.total,Vive.C.Scalar.Ordered.Runtime.room,Bool.false_and,Bool.or_false,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq]
  change some (if Forward.capacity lo stride < value then (⟨false,none⟩ : Outcome) else ⟨value ≤ Forward.capacity lo stride,some value⟩) = _
  simp only [ready,Outcome.fromCount,decide_eq_true_eq,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le]
  by_cases miss : (Forward.capacity lo stride).toNat < value.toNat
  · simp [miss,show ¬value.toNat ≤ (Forward.capacity lo stride).toNat by omega]
  · simp [miss,show value.toNat ≤ (Forward.capacity lo stride).toNat by omega]

theorem ready_inc (cap v : UInt64) :
    (if v = Forward.maximum then none else ready cap (v+1)) =
      if v < cap then some (v+1) else none := by
  have max : Forward.maximum.toNat = 2^64-1 := rfl
  have upper := cap.toNat_lt
  have range := v.toNat_lt
  simp only [ready,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,←UInt64.toNat_inj,max,UInt64.toNat_add]
  change (if v.toNat = 2^64-1 then none else if (v.toNat+1)%2^64 ≤ cap.toNat then some (v+1) else none) = _
  split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega)

theorem index_lt_max (active : (Forward.cmp false).eval lo hi = true) :
    Forward.index false lo hi stride ≠ Forward.maximum := by
  have lt : lo.toNat < hi.toNat := by
    simpa [Forward.cmp,Vive.Core.IR.Cmp.eval,UInt64.lt_iff_toNat_lt] using active
  intro h
  have upper := hi.toNat_lt
  have diff : (hi-lo-1).toNat < 2^64-1 := by
    rw [UInt64.toNat_sub,UInt64.toNat_sub]
    have one : (1:UInt64).toNat = 1 := rfl
    rw [one]
    omega
  have small := Nat.div_le_self (hi-lo-1).toNat stride.toNat
  have impossible := congrArg UInt64.toNat h
  change ((hi-lo-1)/stride).toNat = 2^64-1 at impossible
  rw [UInt64.toNat_div] at impossible
  omega

end ViveProofs.Renderer.Ordered.Runtime
