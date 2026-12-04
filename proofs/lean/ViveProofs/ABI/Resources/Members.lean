-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Representation

/-! Compose a nested release with the subsequent field update.
The updated aggregate contains the cleared child in the same
position, and the trace lists the actual calls in source order. -/
namespace ViveProofs.ABI.Resources

open Vive.C.Resources
open Vive.Core.Reference (Value)

theorem followed {p q : Plan} (a : p.run x = some (y,first)) (b : q.run y = some (z,last_)) :
    (p.followedBy q).run x = some (z,first ++ last_) := by
  unfold Plan.followedBy
  split
  · subst q; cases Option.some.inj b; simpa using a
  split
  · subst p; cases Option.some.inj a; exact b
  unfold Plan.run at a b
  simp [Plan.run,Plan.runBy,a,b]

private theorem updated (xs ys : List Payload) (v w : Payload) :
    (xs ++ v :: ys).set xs.length w = xs ++ w :: ys := by
  induction xs <;> simp_all

theorem field {p : Plan} (xs ys : List Payload) (h : p.run x = some (y,drops)) :
    (Plan.field xs.length p).run (.pack (xs ++ x :: ys)) = some (.pack (xs ++ y :: ys),drops) := by
  unfold Plan.field
  split
  · subst p; cases Option.some.inj h; rfl
  · unfold Plan.run at h
    simp [Plan.run,Plan.runBy,h,updated]

theorem kept (xs : List Payload) : reverse Plan.done.run xs = some (xs,[]) := by
  induction xs <;> simp_all [reverse,Plan.run,Plan.runBy]

theorem array {p : Plan} (ran : reverse p.run xs = some (ys,drops)) :
    (Plan.repeat xs.length p).run (.pack xs) = some (.pack ys,drops) := by
  unfold Plan.repeat
  split
  · subst p; rw [kept] at ran; cases Option.some.inj ran; rfl
  · change reverse (fun v => Plan.runBy retire p v) xs = _ at ran
    simp [Plan.run,Plan.runBy,guard,ran]

end ViveProofs.ABI.Resources
