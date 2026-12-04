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
  simp [Plan.run,a,b]

private theorem updated (xs ys : List Payload) (v w : Payload) :
    (xs ++ v :: ys).set xs.length w = xs ++ w :: ys := by
  induction xs <;> simp_all

theorem field {p : Plan} (xs ys : List Payload) (h : p.run x = some (y,trail)) :
    (Plan.field xs.length p).run (.pack (xs ++ x :: ys)) = some (.pack (xs ++ y :: ys),trail) := by
  unfold Plan.field
  split
  · subst p; cases Option.some.inj h; rfl
  · simp [Plan.run,h,updated]

private theorem kept (xs : List Payload) : reverse Plan.done.run xs = some (xs,[]) := by
  induction xs <;> simp_all [reverse,Plan.run]

theorem array {p : Plan} (ran : reverse p.run xs = some (ys,trail)) :
    (Plan.repeat xs.length p).run (.pack xs) = some (.pack ys,trail) := by
  unfold Plan.repeat
  split
  · subst p; rw [kept] at ran; cases Option.some.inj ran; rfl
  · simp [Plan.run,guard,ran]

end ViveProofs.ABI.Resources
