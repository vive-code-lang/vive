-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Maps.Template
import ViveProofs.CoreSyntax.Physical.Maps.Grid

/-! Each binding substitutes its concrete tag at every matching
    marker. Rendering follows the assignment order and preserves
    the lexical class of template names. -/
namespace ViveProofs.CoreSyntax.Physical.Maps
open Vive.Core.LayoutFamily (Choice)
open Header (Name)
open Text (Replaces)

inductive Renders : Choice → String → String → Prop
  | done : Renders [] n n
  | more (first : Replaces (marker p).toList tag.toList src.toList mid.toList) (rest : Renders more mid out) :
      Renders ((p,tag,l)::more) src out

private theorem present (s) : (marker s).toList ≠ [] := by intro h; cases h

theorem render_iff (c : Choice) (src : String) : Vive.Core.LayoutFamily.name c src = out ↔ Renders c src out := by
  induction c generalizing src with
  | nil =>
    constructor
    · intro h; cases h; exact .done
    · intro h; cases h; rfl
  | cons hd rest ih =>
    obtain ⟨p,v,l⟩ := hd
    change Vive.Core.LayoutFamily.name rest (src.replace (marker p) v) = out ↔ _
    rw [ih]
    constructor
    · intro h; exact .more (Text.replacement _ _ _ (present _)) h
    · intro h
      cases h with
      | more first tail =>
        rw [(Text.replacement_iff (present _)).mpr first]
        exact tail

theorem Renders.spelling (h : Renders choices n out) (valid : Named choices) : ValidTemplate out ↔ ValidTemplate n := by
  induction h with
  | done => exact Iff.rfl
  | more head _ ih =>
    have ⟨key,tag⟩ := valid _ (.head _)
    rw [ih (fun v m => valid v (.tail _ m)),← (Text.replacement_iff (present _)).mpr head]
    exact substitution key tag

end ViveProofs.CoreSyntax.Physical.Maps
