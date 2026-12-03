-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Positions.Arguments
import Vive.Core.Typing.Delta

/-! The checks needed for preserving position parents. They use the
    storage locations of taken and cleared slots, claim descriptors,
    construction and call contracts. -/
namespace Vive.Core.Typing

variable {g : Env} {f : Frame} {op : Op}

def PositionDuty (g : Env) (f : Frame) : Op → Prop
  | .destination (.claim _ view _) => Holds f view true
  | t@(.move ..) | t@(.pack ..) | t@(.unpack ..) | t@(.inject ..) | t@(.caseOf ..)
  | t@(.call ..) => Obligations g f t
  | _ => True

structure PositionUse (g : Env) (f : Frame) (op : Op) : Prop where
  takes : ∀ i, (.take,i) ∈ (operands op).1 → partitioned g op ∨ Available f i
  clears : ∀ i, (.clear,i) ∈ (operands op).1 → Available (result g f op true) i ∨ forgettable (g.slot i)
  duty : PositionDuty g f op

theorem claim_addr : (.address,v) ∈ (operands (.destination (.claim i v x))).1 := by cases x <;> exact .head _

theorem end_member (port : (.clear,i) ∈ (operands (.endLoans ids)).1) : i ∈ ids := by
  have key : (i,.vacant) ∈ changes (.endLoans ids) (fun _ => .live) .maybeScalar := by
    rw [changes_roles]; exact List.mem_filterMap.mpr ⟨_,port,rfl⟩
  simpa [group] using key

theorem Reads.positionUse (h : Reads g f op) : PositionUse g f op := by
  refine ⟨?_,?_,?_⟩
  · exact fun i mem => (h.2.1 _ mem).1.2
  · intro i port
    rcases (h.2.1 _ port).1 with end_ | ⟨allowed,_⟩
    · split at end_ <;> try contradiction
      exact .inl (h.2.2.2 _ (end_member port))
    exact .inr allowed
  unfold PositionDuty
  split <;> first | exact h.2.2.2 | exact (h.2.1 _ claim_addr).1 | trivial

theorem PositionUse.arguments (h : PositionUse g f (.call name ts args ws)) (target : g.callee name = some d) :
    Arguments g f d args := by
  obtain ⟨_,called,valid⟩ := h.duty
  cases Option.some.inj (called.symm.trans target)
  exact valid

end Vive.Core.Typing
