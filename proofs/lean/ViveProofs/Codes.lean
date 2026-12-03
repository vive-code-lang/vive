-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Rewrite

/-! Named code families at the header and logical expression boundaries.
    The optional lookup procedure is expanded before the header reader. -/

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token)

private theorem unjoined {s : String} (name : Grammar.Lexical.Name s) : Codes.qualified? s = none := by
  have noColon : ∀ c ∈ s.toList, c ≠ ':' := by
    unfold Grammar.Lexical.Name at name
    split at name
    · contradiction
    · rename_i c cs shape
      rw [shape]
      intro x mem eq
      rcases List.mem_cons.mp mem with head | tail
      · rw [← head,eq] at name
        exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial ':') name.1
      · have := name.2 x tail
        rw [eq] at this
        exact (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Subsequent ':' false) this
  have plain : s.contains ':' = false := by
    have all := (Text.Suffix.all (i := 0) (Text.Suffix.start s) (fun c => !(c == ':'))).mpr
      (by simpa using noColon)
    simpa [String.contains,String.any] using all
  simp [Codes.qualified?,plain,guard]

private theorem written {d : Vive.Source.Declaration} {family sep colon item : Token}
    (head : d.header.words = "codes" :: family.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") :
    label family (sep::colon::item::tail) = some (family.text,item.text,3) := by
  simp [label,unjoined (added head ok).1.1.1,syntax₁,syntax₂]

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
  exact .named (written head ok syntax₁ syntax₂) ((ordinal head ok ..).mpr member) rest

/-- An unrecognized member fails at the family token before processing the suffix. -/
theorem missing {d : Vive.Source.Declaration} {family sep colon item : Token}
    (head : d.header.words = "codes" :: family.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (absent : item.text ∉ names d.body) :
    (cs.resolve path (family::sep::colon::item::tail).toArray).map Array.toList =
      unknown path family family.text item.text := by
  have none_ : lookup cs family.text item.text = none := by
    cases read : lookup cs family.text item.text with
    | none => rfl
    | some value => exact (absent (List.mem_iff_getElem?.mpr ⟨value,(ordinal head ok ..).mp read⟩)).elim
  apply (resolve_iff ..).mpr
  exact .missing (written head ok syntax₁ syntax₂) none_

end ViveProofs.Codes
