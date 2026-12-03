-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Ordered.Runtime.Expressions

/-! Both forward cases use the same suffix. With zero phase the
headroom checked before the store agrees with the final comparison. -/
namespace ViveProofs.Renderer.Ordered.Runtime
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (WordAt TestAt)
variable {ctx : Bindings} {lo hi stride value : UInt64}

structure Frame (ctx : Bindings) (lo hi stride value : UInt64) : Prop where
  first : ctx.lookup (.name "first") = some (number lo)
  start : ctx.lookup (.name "start") = some (number lo)
  limit : ctx.lookup (.name "limit") = some (number hi)
  step : ctx.lookup (.name "step") = some (number stride)
  down : ctx.lookup (.name "down") = some (truth false)
  post : ctx.lookup (.name "post") = some (truth false)
  k : ctx.lookup (.name "k") = some (number value)
  fresh : resultWord ctx "count" = none

theorem frame (lo hi stride : UInt64) (i : Bool) :
    Frame (inputs lo hi lo (.forward i stride)) lo hi stride 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Frame.set (f : Frame ctx lo hi stride value) (v : UInt64) :
    Frame ((.name "k",number v)::ctx) lo hi stride v :=
  ⟨f.first,f.start,f.limit,f.step,f.down,f.post,rfl,f.fresh⟩

theorem Frame.maximum (f : Frame ctx lo hi stride value) :
    TestAt .specified ctx Expected.full (value == Forward.maximum) :=
  WordAt.eq (read f.k).2 (WordInput.literal _).2

private theorem rejected (f : Frame ctx lo hi stride value) (nz : stride ≠ 0) :
    TestAt .specified ctx (.orElse (.binary .gt Expected.k (Expected.room Expected.first))
      (.andAlso Expected.post Expected.full)) (decide (Forward.capacity lo stride < value)) := by
  have left : TestAt .specified ctx (.binary .gt Expected.k (Expected.room Expected.first))
      (decide (Forward.capacity lo stride < value)) :=
    more (read f.k) (room (flag f.down) (read f.first) (read f.step) nz)
  have right : TestAt .specified ctx (.andAlso Expected.post Expected.full) false :=
    TestAt.flag (and_false (flag f.post))
  simpa only [Bool.or_false] using left.either right

private theorem verified (f : Frame ctx lo hi stride value) (nz : stride ≠ 0) :
    TestAt .specified ((output "count",number value)::ctx)
      (.binary .le (.load (.outer (output "count"))) (Expected.room Expected.start))
      (decide (value ≤ Forward.capacity lo stride)) := by
  let after := (output "count",number value)::ctx
  have lhs : WordInput (lookup after) (.load (.outer (output "count"))) value := read rfl
  have d : after.lookup (.name "down") = some (truth false) := f.down
  have a : after.lookup (.name "start") = some (number lo) := f.start
  have b : after.lookup (.name "step") = some (number stride) := f.step
  exact WordAt.le lhs.2 (room (flag d) (read a) (read b) nz).2

def ready (cap value : UInt64) : Option UInt64 := if value ≤ cap then some value else none

theorem finish (f : Frame ctx lo hi stride value) (nz : stride ≠ 0) :
    Body.result "count" ctx Expected.finish =
      some (.fromCount (ready (Forward.capacity lo stride) value)) := by
  have sum : Workers.WordVal (lookup ctx) (.binary .add Expected.k Expected.post) value :=
    add_false (read f.k) (flag f.post)
  rw [Expected.finish,branch (rejected f nz),failed,bind sum,ret (verified f nz),resultWord_bind,f.fresh]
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
