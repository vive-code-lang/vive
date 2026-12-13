-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Ordinals
import ViveProofs.Wire.Decimal
import ViveProofs.Text.Split

namespace ViveProofs.Codes
open Vive.Surface.Frame

theorem natural_rendered (n : Nat) : Text.Natural (toString n) n :=
  (Text.toNat_iff _).mp ((Wire.Numeral.rendered n).parse (s := toString n))

def render (entry : Entry) : String := entry.1 ++ "=" ++ toString entry.2

theorem assigned_rendered (valid : Grammar.Lexical.Name key) :
    Assigned (render (key,val)) next key val := by
  have name : '=' ∉ key.toList := valid.excludes (by
    unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial
    decide)
  have digits := natural_rendered val
  have value : '=' ∉ (toString val).toList :=
    fun h => (show ¬ Text.Digit '=' by unfold Text.Digit; decide) (digits.digits '=' h)
  have marker : (render (key,val)).contains '=' := by
    apply (Text.contains_iff ..).mpr
    simp [render]
  rw [Assigned, if_pos marker]
  exact ⟨_,(Text.splitOn_two _ '=').mpr ⟨by simp [render],name,value⟩, .inl digits.integer⟩

theorem Reads.canonical (h : Reads xs start raw ys stop) :
    Reads xs start ((ys.drop xs.length).map render) ys stop := by
  induction h with
  | done => simpa using Reads.done
  | @member _ start k i xs _ _ _ _ fresh rest ih =>
    have next := Reads.member (assigned_rendered (next := start) fresh.1) fresh ih
    obtain ⟨more,eq,_⟩ := rest.retains
    simpa [eq,List.drop_append] using next

theorem Numbered.canonical (h : Numbered raw xs) : Numbered (xs.map render) xs := by
  obtain ⟨nonempty,stop,parsed⟩ := h
  exact ⟨nonempty,stop,parsed.canonical⟩

end ViveProofs.Codes
