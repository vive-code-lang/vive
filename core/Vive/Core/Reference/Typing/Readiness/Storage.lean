-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Operands
import Vive.Core.Reference.FrameOccupancy.Ready.StorageInputs
import Vive.Core.Typing.Signature

/-! A well-formed referent can contain owning storage. Its type
    excludes another borrowed descriptor as a referent. -/
namespace Vive.Core.Reference.Typed
open Typing
open FrameOccupancy.Composition (layout Fact StorageOperand StorageRead)

private theorem slot_type (sig : Signature g) (bound : i < g.slots.size) :
    SlotType g.records g.caller.params (g.ty i) := by
  obtain ⟨_, _, _, _, _, _, _, slots⟩ := sig
  have hit : (g.slots[i], i) ∈ g.slots.toList.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp [bound])
  simpa [Env.ty, Env.slot, bound] using (slots _ hit).1


def accepts (rs : List Record) (t : Ty) (want : StorageRead) :=
  match layout rs t with
  | .reference u => want.accepts true (layout rs u)
  | k => want.accepts false k

theorem storage_input (held : a[i]! = .data (layout rs t)) (valid : accepts rs t kind) :
    StorageOperand rs a i kind := by
  simp only [StorageOperand, held, Fact.kind, Option.any_some]
  exact valid

theorem words_input (h : t ∈ [Ty.owner, .span, .ref .owner]) : accepts rs t .words := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

theorem buffer_input {t : Ty} (h : t.referent matches .buf _) : accepts rs t .buffer := by
  cases t <;> try contradiction
  case buf => rfl
  case ref t => cases t <;> first | rfl | contradiction

theorem indexed_input {t : Ty} (h : t.referent matches .slots _) : accepts rs t .indexed := by
  cases t <;> try contradiction
  case slots => rfl
  case ref t => cases t <;> first | rfl | contradiction

theorem length_input (sig : Signature g) (types : HasOperands g (.len d i)) : accepts g.records (g.ty i) .length := by
  have type_ := slot_type sig (types.2.1 (.read,i) List.mem_cons_self)
  have length := types.1.2
  generalize g.ty i = t at type_ length ⊢
  cases t <;> first | rfl | contradiction | skip
  case host h => cases h <;> first | rfl | contradiction
  case ref t => cases t <;> first | rfl | contradiction | cases type_

theorem cell_input (sig : Signature g) (types : HasOperands g (.borrowCell d i x)) :
    accepts g.records (g.ty i) .cell := by
  have bounds := types.2.1
  operand_facts at bounds
  have type_ := slot_type sig bounds.1
  have allowed := types.1.1
  generalize g.ty i = t at type_ allowed ⊢
  cases t <;> first | rfl | contradiction | skip
  case ref t => cases t <;> first | rfl | contradiction | cases type_

theorem window_input (sig : Signature g) (types : HasOperands g (.openSlice d i x y)) :
    accepts g.records (g.ty i) .window := by
  have bounds := types.2.1
  operand_facts at bounds
  have type_ := slot_type sig bounds.1
  have allowed := types.1.1
  generalize g.ty i = t at type_ allowed ⊢
  cases t <;> first | rfl | contradiction | skip
  case ref t => cases t <;> first | rfl | contradiction | cases type_

end Vive.Core.Reference.Typed
