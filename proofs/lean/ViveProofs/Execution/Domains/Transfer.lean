-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Scalar
import ViveProofs.Execution.Domains.Object
import ViveProofs.Execution.Domains.Variant
import ViveProofs.Execution.Domains.Indexed
import ViveProofs.Execution.Domains.Buffers
import ViveProofs.Execution.Domains.Compaction
import ViveProofs.Execution.Domains.Copies
import ViveProofs.Execution.Domains.Supplied
import ViveProofs.Execution.Domains.Pools
import Vive.Core.ScalarForwarding

/-! Primitive preservation for every typed instruction of the sequential interpreter, including arena finish with its typed backing. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

variable {g : Env}

private theorem view (h : ty.octetCarrier.isByteView) : relevant rs ty = false := by cases ty <;> first | rfl | contradiction

theorem State.advance (h : State g s) (forms : RecordForms g.records) (tags : Typed.WordTags g.records)
    (types : HasOperands g op) (backing : Backing g s m op) (ran : runOp policy s m op = .ok out) :
    Values g.records g.slots out.slots := by
  have shape := types.1
  cases op
  case destination => exact h.destination shape backing ran
  case object => exact h.objects shape ran
  case restore => exact h.restored shape ran
  case host => exact h.host forms shape ran
  case scalar =>
    obtain ⟨v,result,done⟩ := Result.bind_ok ran
    cases v <;> cases done
    · exact h.values
    exact h.values.put (scalar h.values types result)
  case move =>
    obtain ⟨_,read,done⟩ := Result.bind_ok ran
    cases done
    exact (h.values.clear _).put (shape.2.1.symm ▸ h.read read)
  case clear => cases ran; exact h.values.clear _
  case drop =>
    obtain ⟨_,_,done⟩ := Result.bind_ok ran
    cases done
    exact h.values.clear _
  case releaseEmpty =>
    obtain ⟨_,_,next⟩ := Result.bind_ok ran
    dsimp only at next
    split at next <;> try contradiction
    all_goals
      simp only [pure_bind] at next
      split at next <;> cases next <;> first | exact h.values | exact h.values.clear _
  case endLoans => cases ran; exact h.values.remove _
  case pack => exact h.pack shape ran
  case unpack => exact h.unpack shape ran
  case inject => exact h.inject forms tags shape ran
  case caseOf => exact h.caseOf forms shape ran
  case reserve => exact h.reserve shape ran
  case init | sinit => exact h.initializes shape ran rfl
  case cellNew => exact h.cellNew shape ran
  case cellTake => exact h.cellTake shape ran
  case cellStorage => exact h.cellStorage shape ran
  case exchange => exact h.exchange shape ran
  case smove | smoveWithin | srotate | sput | stake | exchangeField => exact h.sparse shape ran rfl
  case put | take | shrinkTo | swap | reverseRange => exact h.dense shape ran rfl
  case compactOpen | compactClose | compactNext | compactNextBack | compactKeep | compactLast => exact h.compact shape ran rfl
  case copyWithin | copyFromSlice | appendSlice | extendWithin | fillRange => exact h.copies shape ran rfl
  case borrow => exact h.borrow shape ran
  case borrowCell => exact h.borrowCell shape ran
  case openSlice => exact h.openSlice shape ran
  case bank | protocol | choice | call | openScalar | hash | hashRef | compareKeys | equal | relateRefs => cases ran
  case boolEq =>
    repeat' obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    cases ran; exact h.values
  case' openWindow w => cases w
  all_goals
    apply h.values.outside
    intro i relevant_
    apply ScalarInputs.primitive_keeps ran
    simp [ScalarInputs.primitiveKeeps,ScalarInputs.written,Range.writtenSlots]
  all_goals
    simp only [Shape] at shape
    try constructor
  all_goals
    intro eq
    -- Every remaining destination is a word, owner or byte descriptor.
    subst i
    first
    | rw [shape] at relevant_; contradiction
    | rw [shape.1] at relevant_; contradiction
    | rw [shape.2.1] at relevant_; contradiction
    | rw [view shape.2.1] at relevant_; contradiction
    | have kind := (Ty.elementLoan_spec shape).2.1
      generalize g.ty _ = ty at relevant_ kind
      cases ty <;> contradiction

end ViveProofs.Execution.Domains
