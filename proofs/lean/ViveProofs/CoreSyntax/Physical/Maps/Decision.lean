-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Publication

/-! Recognize the exact source spelling of each concrete map. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core.Syntax (MapHeader)

def Shape (hidden : Bool) (args : List String) :=
  ∃ h s, HeaderForm args h ∧ Resolved h hidden s

instance : Decidable (Shape hidden ws) := by
  cases e : MapHeader.parse ws with
  | error _ => exact .isFalse (fun ⟨_,_,form,_⟩ => by rw [header_iff.mpr form] at e; cases e)
  | ok h =>
    cases done : h.spec hidden with
    | ok s => exact .isTrue ⟨h,s,header_iff.mp e,spec_iff.mp done⟩
    | error _ =>
      apply isFalse
      rintro ⟨_,_,form,resolved⟩
      rw [header_iff.mpr form] at e
      cases e
      rw [spec_iff.mpr resolved] at done
      cases done

def Start (ws : List String) := ∃ hidden args, ws = Vive.Source.sourceHeader (start hidden args) ∧ Shape hidden args

private def pattern : List String → Prop
  | "pub"::"map"::args => Shape false args
  | "map"::args => Shape true args
  | _ => False

private theorem pattern_iff : pattern ws ↔ Start ws := by
  constructor
  · unfold pattern; split
    · exact fun h => ⟨false,_,rfl,h⟩
    · exact fun h => ⟨true,_,rfl,h⟩
    · intro h; contradiction
  · rintro ⟨hidden,args,rfl,h⟩; cases hidden <;> exact h

instance : Decidable (Start ws) := by
  letI : Decidable (pattern ws) := by unfold pattern; split <;> infer_instance
  exact decidable_of_iff (pattern ws) pattern_iff

end ViveProofs.CoreSyntax.Physical.Maps
