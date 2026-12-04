-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Representation

/-! Compose a nested release with the subsequent field update.
The updated aggregate contains the cleared child in the same
position, and the trace lists the actual calls in source order. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

variable {go : Handler}

theorem followed {p q : Plan} (a : p.under go x = some (y,first)) (b : q.under go y = some (z,last_)) :
    (p.followedBy q).under go x = some (z,first ++ last_) := by
  unfold Plan.followedBy
  split
  · subst q; cases Option.some.inj b; simpa using a
  split
  · subst p; cases Option.some.inj a; exact b
  unfold Plan.under at a b
  simp [Plan.under,Plan.follow,a,b]

private theorem updated (xs ys : List Payload) (v w : Payload) :
    (xs ++ v :: ys).set xs.length w = xs ++ w :: ys := by
  induction xs <;> simp_all

theorem field {p : Plan} (xs ys : List Payload) (h : p.under go x = some (y,drops)) :
    (Plan.field xs.length p).under go (.pack (xs ++ x :: ys)) = some (.pack (xs ++ y :: ys),drops) := by
  unfold Plan.field
  split
  · subst p; cases Option.some.inj h; rfl
  · unfold Plan.under at h
    simp [Plan.under,Plan.follow,h,updated]

theorem kept (xs : List Payload) : reverse (Plan.done.under go) xs = some (xs,[]) := by
  induction xs <;> simp_all [reverse,Plan.under,Plan.follow]

theorem array {p : Plan} (ran : reverse (p.under go) xs = some (ys,drops)) :
    (Plan.repeat xs.length p).under go (.pack xs) = some (.pack ys,drops) := by
  unfold Plan.repeat
  split
  · subst p; rw [kept] at ran; cases Option.some.inj ran; rfl
  · change reverse (fun v => Plan.follow retire go p v) xs = _ at ran
    simp [Plan.under,Plan.follow,guard,ran]

end ViveProofs.ABI.Resources
