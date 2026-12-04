-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.TaskPair.Generated.Schedule

/-! The caller allocates and clones one token before launch. Refusal to allocate returns through the private failure branch. Both a refused launch and a completed join release two handles and return through the selected parent continuation. -/
namespace Vive.C.Sync.TaskPair.Generated

open Native (Recipe Keys notes)
open Joined (Side)
open Callback.Workers (Term)
open Callback.Workers (Program Mode Return concrete)
open Native (TestHead LiveHead TestPair LivePair Branch Cursor Run Descriptor Holds)
open Atomic (Heap)
variable {p : Program} {x : Keys} {h : Heap}

def bound (p : Program) := max (Native.cost p) retiring.length

theorem enough (fit : bound p ≤ n) : Native.Holds p n := Nat.le_trans (Nat.le_max_left ..) fit

theorem capacity (fit : bound p ≤ n) : 2 ≤ n := Nat.le_trans (Nat.le_max_right ..) fit

variable (pl : PlanAt p sym c (zero x.count)) (lib : Atomic.Checked text) (fit : bound p ≤ n)
include lib fit

theorem PlanAt.first_ (path : Native.posts p pl.initial rs = some last) (stop : Native.pending last = false)
    (batch : Native.Batch h [a] (notes x rs) k) (limit : rs.length ≤ 2) :
    first_ p n text sym x.count a h = some ⟨Native.Bind.head x.env.map last,notes x rs,k⟩ := by
  rw [Generated.first_,began pl.entered (enough fit)]
  exact Native.drained (enough fit) lib path stop batch (Nat.le_trans limit (capacity fit))

theorem resumed {at_ : Cursor Term Nat} (path : tail_ p at_ = some (returned (zero x.count) val)) (free : h x.token = none) (t : Phase) :
    Native.resume p n text (scene h x t) (Native.Bind.cursor x.env.map at_) =
      some (answer x.count (val.map x.env.eval) (notes x retiring) h) := by
  obtain ⟨a,start_,finish_⟩ := Option.bind_eq_some.mp path
  have enter_ := Native.Bind.seek (Native.preserves x.env) start_ (enough fit)
  have end_ := Native.drained (enough fit) lib finish_ rfl (closed free t) (capacity fit)
  rw [returned,output,param_eq] at end_
  simp [Native.resume,enter_,end_,Native.endAt,answer]

include pl

theorem PlanAt.denied : run p n text sym x.count none launch_ order h = some (answer x.count none (notes x Recipe.denial) h) := by
  have stop := pl.first_ lib fit pl.refusal rfl (TaskPair.denied h) (by change 1 ≤ 2; decide)
  rw [returned,output,param_eq] at stop
  simp [run,stop,Native.go,Native.endAt,answer]

theorem PlanAt.opened : Generated.first_ p n text sym x.count (some x.token) h =
    some ⟨.fork (Native.Bind.branch x.env.map pl.fork),notes x opening,scene h x (Phase.start (zero x.count))⟩ :=
  pl.first_ lib fit pl.prefix_ rfl (TaskPair.opened h x) (by change 2 ≤ 2; decide)

theorem PlanAt.unstarted (free : h x.token = none) : run p n text sym x.count (some x.token) false order h =
    some (answer x.count (some x.count) (notes x (opening ++ retiring)) h) := by
  have end_ := resumed lib fit pl.declined free (Phase.start (zero x.count))
  change Native.resume _ _ _ _ (Native.Bind.branch x.env.map pl.fork).decline = _ at end_
  simp [run,pl.opened lib fit,Native.go,Native.together,end_,Run.prepend,answer,param_eq,notes]

end Vive.C.Sync.TaskPair.Generated
