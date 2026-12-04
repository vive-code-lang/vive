-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Generation

/-! A change of lexical phase preserves every suggestion
    and all required type equations. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

/-- Giving the entry state the accumulated suggestions
    makes the ordinary frame projection applicable. -/
def aligned (q z : Problem) := {q with defaults := z.defaults}

theorem alignment (ready : Ready q) : Ready (aligned q z) :=
  ⟨ready.valid,ready.boolean,ready.anchors,ready.bindings⟩

theorem Moves.align (h : Moves q z cs phase) : Change (aligned q z) z cs phase :=
  ⟨h.ready,congrArg (fun p => aligned p z) h.same,h.size,h.checks,h.bounded,h.preserves⟩

theorem Issued.group (h : Issued r q ctx spec_ x z cs hs phase) : Issued r q ctx spec_ x z cs hs .group :=
  ⟨⟨h.move.group,h.values.result,h.values.sound,h.values.complete⟩,h.records⟩

theorem Issued.block (h : Issued r q ctx spec_ x z cs hs) : Issued r q ctx spec_ x z cs hs .block :=
  ⟨⟨h.move.block,h.values.result,h.values.sound,h.values.complete⟩,h.records⟩

theorem Describes.group (h : Describes r q ctx spec_ result phase) : Describes r q ctx spec_ result .group := by
  cases result with
  | error => exact h
  | ok => obtain ⟨cs,hs,gen⟩ := h; exact ⟨cs,hs,gen.group⟩

theorem Describes.block (h : Describes r q ctx spec_ result) : Describes r q ctx spec_ result .block := by
  cases result with
  | error => exact h
  | ok => obtain ⟨cs,hs,gen⟩ := h; exact ⟨cs,hs,gen.block⟩

end ViveProofs.Inference.Bodies.Conversions
