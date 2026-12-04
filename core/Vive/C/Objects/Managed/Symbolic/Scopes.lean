-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Through
import Vive.C.Service.Body.Calls

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

theorem retire_same : retire f visible (fill e w) v = fill e (retire f visible w v) := by
  simp only [retire]
  split <;> rfl

private theorem retireAll (xs : Storage.Bindings) :
    xs.foldl (retire f visible) (fill e w) = fill e (xs.foldl (retire f visible) w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldl_cons,retire_same,ih]

theorem introduce_to (w : World) (v : Storage.Binding) :
    Through (fill e) (introduce f fresh w v) (introduce f fresh (fill e w) v) := by
  unfold introduce
  apply Through.static
  intro _
  simp only [life,serial]
  apply Through.static
  intro n
  split
  · apply Through.returns
    simp only [fill,update,Option.map]
  · apply Through.returns
    rfl

theorem scope_to : Through (active e) (scope a visible fresh) (scope (active e a) visible fresh) := by
  simp only [scope,active,retireAll]
  apply Through.bind (Through.foldl _ introduce_to)
  intro _
  apply Through.returns
  rfl

theorem close_same (f : Frame) : f.close (fill e w) = fill e (f.close w) := by
  simp only [Frame.close,fill,width]
  split <;> simp [cells]

theorem leave_same (ks : List Caller) : leave n seen (fill e w) ks = status e (leave n seen w ks) := by
  induction ks generalizing n seen w with
  | nil => rfl
  | cons _ _ ih =>
    simp only [leave,close_same]
    split <;> first | exact ih | rfl

theorem ret_same : ret (active e a) n = status e (ret a n) := by
  simp only [ret,active,close_same,leave_same]

theorem jump_same (label : String) : (active e a).jump (fill e w) label = status e (a.jump w label) := rfl

end Vive.C.Objects.Managed.Symbolic
