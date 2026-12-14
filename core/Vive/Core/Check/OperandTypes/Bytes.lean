-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.OperandTypes.Dispatch
import Vive.Core.Check.Resolve.Bytes
import Vive.Core.Result.Lists
import Vive.Core.Typing.Traversal

/-! Byte windows, spans and word owners preserve their element
    access and descriptor requirements. -/
namespace Vive.Core.Check.OperandScope
open Result

private theorem widthOfBytes {g : Typing.Env} (dest : g.ty i = .word) (bytes : (g.ty j).isByteView) : Typing.Shape g (.len i j) := by
  refine ⟨dest,?_⟩
  cases eq : g.ty j <;> rw [eq] at bytes <;> first | rfl | contradiction

private theorem readable (h : Ty.isByteView t) : t.octetCarrier.isByteView := by
  unfold Ty.octetCarrier
  split <;> first | contradiction | simpa

private theorem writable {ty : Ty} (h : ty = Ty.bytesOf true ty.packedFormat?) :
    ty.octetCarrier = .mutbytes := by
  rw [h]
  cases ty.packedFormat? <;> rfl

private theorem Matched.ownerWords (m : Matched d g) {names : List String} :
    Ensures (Typing.HasOperands g) (do return .fromWords (← d.typed name .owner) (← names.mapM d.word)) := by
  apply through m.checkedTyped
  rintro i ⟨hi,ty⟩
  apply ensures_bind.mpr
  intro args hit
  apply (ensures_pure _).mpr
  refine ⟨ty,?_⟩
  rw [Typing.Traversal.fromWords]
  refine ⟨by simpa using hi,?_⟩
  intro k mem
  obtain ⟨a,inside,cell⟩ := List.mem_flatMap.mp mem
  cases a <;> try contradiction
  cases List.mem_singleton.mp cell
  obtain ⟨_,_,h⟩ := mapM_produced hit (List.mem_reverse.mp inside)
  exact ⟨(m.word h).1,.inr (m.word h).2⟩

theorem Matched.bytes (m : Matched d g) :
    Ensures (Typing.HasOperands g) (resolveByteOp d words) := by
  opcodeCases resolveByteOp
  case fallback => exact ensures_throw _
  case owner_from => exact m.ownerWords
  case bytes_len =>
    operandsOf m
    operandShape
    apply widthOfBytes <;> assumption
  all_goals operandsOf m
  all_goals directOperands
  all_goals first | apply writable; assumption | apply readable; assumption

end Vive.Core.Check.OperandScope
