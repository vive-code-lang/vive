-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Trips.Formula
import ViveProofs.Renderer.Ordered.Runtime.Shift

/-! The shared count suffix checks representability of the final
    comparison, writes the count and checks the final increment
    from the original start. These positions can differ when the
    comparison has a phase or follows the body. -/
namespace ViveProofs.Renderer.Ordered.Runtime
open Vive.C.Scalar Vive.C.Scalar.Ordered Vive.C.Scalar.Ordered.Runtime
open Vive.C.Views.Runtime (Body Bindings lookup number)
open Renderer.Views.Runtime (WordAt TestAt)
variable {ctx : Bindings} {lo hi stride value : UInt64} {get : Lookup}

structure Frame (ctx : Bindings) (lo hi stride value : UInt64) (first_ : UInt64 := lo) (down_ post_ : Bool := false) : Prop where
  first : ctx.lookup (.name "first") = some (number first_)
  start : ctx.lookup (.name "start") = some (number lo)
  limit : ctx.lookup (.name "limit") = some (number hi)
  step : ctx.lookup (.name "step") = some (number stride)
  down : ctx.lookup (.name "down") = some (truth down_)
  post : ctx.lookup (.name "post") = some (truth post_)
  k : ctx.lookup (.name "k") = some (number value)
  fresh : resultWord ctx "count" = none

theorem frameAt (lo hi first : UInt64) (p : CountParams) :
    Frame (inputs lo hi first p) lo hi p.step 0 first p.down p.post :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem frame (lo hi stride : UInt64) (i : Bool) :
    Frame (inputs lo hi lo (.forward i stride)) lo hi stride 0 :=
  frameAt lo hi lo (.forward i stride)

variable {first : UInt64} {down post : Bool}

theorem Frame.set (f : Frame ctx lo hi stride value first down post) (v : UInt64) :
    Frame ((.name "k",number v)::ctx) lo hi stride v first down post :=
  ⟨f.first,f.start,f.limit,f.step,f.down,f.post,rfl,f.fresh⟩

theorem Frame.maximum (f : Frame ctx lo hi stride value first down post) :
    TestAt .specified ctx Expected.full (value == Forward.maximum) :=
  WordAt.eq (read f.k).2 (WordInput.literal _).2

private theorem capacity (direction : Expected.down.eval get = some (truth down)) (base : WordInput get x n)
    (step : WordInput get Expected.step stride) (nz : stride ≠ 0) :
    WordInput get (Expected.room x) (Vive.C.Scalar.Ordered.Runtime.room down n / stride) :=
  (select direction base ((WordInput.literal Forward.maximum).minus base)).div step nz

private theorem rejected (f : Frame ctx lo hi stride value first down post) (nz : stride ≠ 0) :
    TestAt .specified ctx (.orElse (.binary .gt Expected.k (Expected.room Expected.first))
      (.andAlso Expected.post Expected.full))
      (Vive.C.Scalar.Ordered.Runtime.room down first / stride < value || (post && value == Forward.maximum)) :=
  (more (read f.k) (capacity (flag f.down) (read f.first) (read f.step) nz)).either
    ((TestAt.flag (flag f.post)).both f.maximum)

private theorem verified (f : Frame ctx lo hi stride value first down post) (nz : stride ≠ 0) (n : UInt64) :
    TestAt .specified ((output "count",number n)::ctx)
      (.binary .le (.load (.outer (output "count"))) (Expected.room Expected.start))
      (decide (n ≤ Vive.C.Scalar.Ordered.Runtime.room down lo / stride)) := by
  let after := (output "count",number n)::ctx
  have lhs : WordInput (lookup after) (.load (.outer (output "count"))) n := read rfl
  have d : after.lookup (.name "down") = some (truth down) := f.down
  have a : after.lookup (.name "start") = some (number lo) := f.start
  have b : after.lookup (.name "step") = some (number stride) := f.step
  exact WordAt.le lhs.2 (capacity (flag d) (read a) (read b) nz).2

private theorem Frame.total (f : Frame ctx lo hi stride value first down post) :
    Workers.WordVal (lookup ctx) (.binary .add Expected.k Expected.post) (Trips.total value post) := by
  cases post
  · exact add_false (read f.k) (flag f.post)
  · have h : Workers.WordVal (lookup ctx) Expected.k value := (read f.k).2
    have v : Expected.post.eval (lookup ctx) = some (truth true) := flag f.post
    unfold Workers.WordVal Eval
    rw [Expr.eval,h,v]
    exact Words.add value 1

theorem publication (f : Frame ctx lo hi stride value first down post) (nz : stride ≠ 0) :
    Body.result "count" ctx Expected.finish = some (Trips.published lo first stride down post value) := by
  rw [Expected.finish,branch (rejected f nz),failed,bind f.total,ret (verified f nz _),resultWord_bind,f.fresh]
  unfold Trips.published
  split <;> rfl

end ViveProofs.Renderer.Ordered.Runtime
