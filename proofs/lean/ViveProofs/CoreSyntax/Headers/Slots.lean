-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Headers.Logical
import ViveProofs.CoreSyntax.File.Continuation

/-! Resolve the shape of a slot declaration from its complete header.
    Logical slots use the same input and reader as a single-row header. -/
namespace ViveProofs.CoreSyntax.Headers
open Vive.Source (structuredSlots structuredProc callableHead lineTokens)
open Vive.Source.Rows (Row nesting)
open Vive.Source.Headers (Context Scope Entry)
open Header (bind_iff)

def Slots (text : String) (ctx : Context) (r : Row) (s t : Scope) (e : Entry) :=
  if nesting r.slice 0 == 0 then
    if structuredProc r.slice then Logical ctx r s t e
    else ctx.physical s r (lineTokens r.slice) (callableHead r.slice "proc") = .ok t ∧ e = .skip
  else
    ∃ view stop, File.Continued text r view stop ∧
      if structuredProc r.slice && structuredSlots (lineTokens view.slice) then Logical ctx r s t e
      else ctx.physical s view (lineTokens view.slice) (callableHead r.slice "proc") = .ok t ∧
        e = .continued (stop.number-r.number)

theorem slots_iff (auth : File.Authored text r) (ctx : Context) :
    ctx.slots s r = .ok (t,e) ↔ Slots text ctx r s t e := by
  unfold Context.slots Slots structuredProc
  dsimp only
  split
  · split
    · exact logical_iff ..
    · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
      simp [←and_assoc,exists_and_right,eq_comm]
  simp only [bind_iff,Prod.exists,File.continued_iff auth]
  apply exists_congr; intro view
  apply exists_congr; intro stop
  apply and_congr_right; intro _
  split
  · exact logical_iff ..
  · simp only [bind_iff,pure,Except.pure,Except.ok.injEq,Prod.mk.injEq]
    simp [←and_assoc,exists_and_right,eq_comm]

theorem Slots.entries (h : Slots text ctx r s t e) :
    (Vive.Source.Bodies.logicalHead r.slice ∧ Logical ctx r s t e) ∨ e = .skip ∨ ∃ n, e = .continued n := by
  have logical (x : structuredProc r.slice) : Vive.Source.Bodies.logicalHead r.slice := by
    simp [Vive.Source.Bodies.logicalHead,x]
  unfold Slots at h
  split at h
  · split at h
    · exact .inl ⟨logical (by assumption),h⟩
    · exact .inr (.inl h.2)
  obtain ⟨_,_,_,h⟩ := h
  split at h
  · rename_i both
    exact .inl ⟨logical (Bool.and_eq_true_iff.mp both).1,h⟩
  · exact .inr (.inr ⟨_,h.2⟩)

end ViveProofs.CoreSyntax.Headers
