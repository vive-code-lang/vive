-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Group.Reach
import Vive.Core.Native.ObjectC.Locals.Transfer
import Vive.Core.Reference.Typing.Readiness

namespace ViveProofs.Renderer.Objects.Locals
open Vive Core Reference Native
open ObjectC.Group (Image Member)
open Reference.Typed
variable {p : Checked} {u : C.TranslationUnit} {im : Image p root sym u}
variable {pc : Nat} {f : Member p u}

theorem active (rule : ObjectC.Locals.Rule ctx op yes no b) (typed : Core.Typing.WellTyped p root notes)
    (h : Active p root notes policy f.proc input pc slots)
    (ins : f.proc.code[pc]? = some (.step op y n)) (im : Image p root sym u) :
    ∃ effect, runOp policy slots m op = .ok effect ∧ Active p root notes policy f.proc input (if effect.ok then y else n) effect.slots := by
  obtain ⟨types,reads⟩ := local_operands typed h.position.reached ins
  have sig := (typed.atProc _ (List.mem_of_find?_eq_some (Group.source f))).1.1
  have direct_ : direct op := by cases rule <;> rfl
  have text_ : TextRegions slots m op := by cases rule <;> trivial
  have st := h.physical.retire op
  have backing : Typed.Backing (Core.Typing.env p f.proc.decl notes.plan) slots m op := by cases rule <;> trivial
  obtain ⟨effect,run⟩ := st.runs (policy := policy) im.records.1 sig types reads direct_ text_
  have ok := st.step im.records.1 im.records.2 types reads backing run
  exact ⟨effect,run,h.op typed (Group.dispatch im) ins run ok⟩

end ViveProofs.Renderer.Objects.Locals
