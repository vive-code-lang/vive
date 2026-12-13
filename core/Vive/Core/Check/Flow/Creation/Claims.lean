-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Sources
import Vive.Core.Check.Join.Inputs
import Vive.Core.Typing.Positions.Parents
import Vive.Core.Typing.Traversal

/-! A qualified move names an exact position or an ordered pair.
    A destination ticket refers to the actual pool view, and a local
    span is formed with the lender selected by its instruction. -/
namespace Vive.Core.Check.Flow.Creation
open Typing
open Check.Join (Source)
variable {g : Env} {i : Nat}

private theorem positionOf (src : Source g) (no : (g.ty i).isBorrowed = false) (hit : g.roots i = some r) : position r := by
  have hi := roots_bound hit
  have loan : (g.ty i).isLoan = false := by
    cases eq : g.ty i <;> rw [eq] at no <;> first | rfl | contradiction
  by_cases simple : (g.ty i).scopedRoots? g.records = none
  · rw [src.value hi ⟨loan,simple⟩] at hit; contradiction
  have forms := (src.match_ hi).position (Option.isSome_iff_ne_none.mpr simple)
  obtain ⟨o,origin,rfl⟩ := Option.map_eq_some.mp hit
  cases o <;> try rfl
  simp [Slot.exactRoot?,Slot.productRoots?,origin,LoanOrigin.exact?,LoanOrigin.product?] at forms

theorem span (src : Source g) (type_ : Shape g (.openSpan i a b c)) : g.roots i = none := by
  cases hit : g.roots i
  · rfl
  have hi := roots_bound hit
  have named : g.caller.slots[i]? = some (g.slot i) := by
    have found := List.mem_zipIdx_iff_getElem?.mp (g.member hi)
    simpa [src.layout] using found
  rw [Proc.slots,List.getElem?_append_right type_.1] at named
  have local_ := src.claims.2.2.1 _ (List.mem_of_getElem? named)
  have plain : (g.ty i).scopedRoots? g.records = none := by rw [type_.2.1]; rfl
  rcases local_ plain with absent | window
  · simp [Env.roots,origins,absent] at hit
  have shape := type_.2.1
  unfold Env.ty at shape
  simp [Slot.localWindow,shape,show Ty.span.isWindow = false from rfl] at window

theorem ticket (src : Source g) (types : HasOperands g (.destination (.claim i a j))) :
    g.roots i = some (.exact a none) := by
  have h : Ticket g i a := types.1
  apply h.located src.claims.2.2.2 src.layout
  exact types.2.1 (.address,a) (by simp [Traversal.operands_eq,Operation.traverse,StateT.run_bind,StateT.run_pure,Traversal.recordSlot_run,Traversal.recordArg_run])

theorem backed (src : Source g) (types : HasOperands g op) : Backed g op := by
  unfold Backed
  split
  · intro r named
    exact positionOf src (types.1.2.1 ▸ types.1.2.2) (Option.mem_toList.mp named)
  · rw [ticket src types]
    simp [LoanOrigin.roots]
  · rw [span src types.1]; simp
  trivial

end Vive.Core.Check.Flow.Creation
