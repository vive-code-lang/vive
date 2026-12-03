-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Rewrite

/-! Named code families at the header and logical expression boundaries.
    The optional lookup procedure is expanded before the header reader. -/

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token)

private theorem active {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: family :: opts)
    (ok : Codes.add prior d = .ok cs) : cs.isEmpty = false := by
  obtain ⟨_,map,_,rfl⟩ := added head ok
  simp

/-- A qualified name at the start of a token stream becomes its authored
    ordinal. The replacement retains the original location and provenance.
    Resolution continues on the remaining tokens. -/
theorem substitute {d : Vive.Source.Declaration} {family sep colon item : Token}
    (head : d.header.words = "codes" :: family.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (member : (names d.body)[i]? = some item.text)
    (rest : Rewrite cs path tail result) :
    (cs.resolve path (family::sep::colon::item::tail).toArray).map Array.toList =
      result.map (token family i :: ·) := by
  apply (resolve_iff ..).mpr
  rw [Resolved, active head ok]
  exact .named ⟨_,_,_,rfl,syntax₁,syntax₂⟩ ((ordinal head ok ..).mpr member) rest

/-- An unrecognized member fails at the family token before processing the suffix. -/
theorem missing {d : Vive.Source.Declaration} {family sep colon item : Token}
    (head : d.header.words = "codes" :: family.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (absent : item.text ∉ names d.body) :
    (cs.resolve path (family::sep::colon::item::tail).toArray).map Array.toList =
      unknown path family item.text := by
  have none_ : lookup cs family.text item.text = none := by
    cases read : lookup cs family.text item.text with
    | none => rfl
    | some value => exact (absent (List.mem_iff_getElem?.mpr ⟨value,(ordinal head ok ..).mp read⟩)).elim
  apply (resolve_iff ..).mpr
  rw [Resolved, active head ok]
  exact .missing ⟨_,_,_,rfl,syntax₁,syntax₂⟩ none_

end ViveProofs.Codes
