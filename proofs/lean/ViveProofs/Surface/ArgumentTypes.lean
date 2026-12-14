-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Arguments

/-! Type selection for a computed argument and its source replay. -/
namespace ViveProofs.Surface.ArgumentTypes
open Vive.Surface.Frame (Callable booleanSyntax needsTypeArgument unanchored)
open Vive.Source (Formal)

def Abstract (c : Callable) (f : Formal) :=
  ∃ ty, f.type = some ty ∧ ¬c.typeParams.isEmpty ∧ needsTypeArgument c.typeParams (unanchored ty)

theorem Abstract.noHint (h : Abstract c f) : c.inputHint f = none := by
  obtain ⟨_,typed,params,pending⟩ := h
  simp [Callable.inputHint,params,typed,pending]

/-- An abstract formal contributes no names to the caller's choice of
    storage. Renaming it leaves that choice unchanged in the same context. -/
theorem Abstract.rename (a : Abstract c f) (b : Abstract d g) :
    c.inputType? s shapes e f hint = d.inputType? s shapes e g hint := by
  have x := a.noHint
  have y := b.noHint
  obtain ⟨_,i,_⟩ := a
  obtain ⟨_,j,_⟩ := b
  simp only [Callable.inputType?,i,j,Option.isNone_some,x,y,Bool.false_and]

/-- A selected type comes from context or from Boolean syntax. -/
theorem Abstract.origin (h : Abstract c f) (selected : c.inputType? s shapes e f hint = some target) :
    hint = some target ∨ (hint = none ∧ booleanSyntax e ∧ target = "bool") := by
  have unknown := h.noHint
  obtain ⟨_,typed,_⟩ := h
  cases hint <;> cases b : booleanSyntax e <;>
    simp [Callable.inputType?,typed,unknown,b] at selected ⊢
  all_goals repeat' (split at selected <;> simp_all)

end ViveProofs.Surface.ArgumentTypes
