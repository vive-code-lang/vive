-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Subset
import ViveProofs.CodeColumns.Scope.Source
import ViveProofs.Codes.Archive
import ViveProofs.Codes.Lookup
import ViveProofs.Codes.CHeader
import ViveProofs.CodeColumns.Archive

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token)

/-- The suffix selects a single bit only on a code name. A call to a
    method named mask does not project the ordinal. -/
def masked (name : String) (tail : List Token) : Bool :=
  tail[0]?.any (·.text == ".") && tail[1]?.any (·.text == "mask") &&
    !tail[2]?.any (·.text == "(") && Vive.Identifier.valid name

private theorem written {d : Vive.Source.Declaration} {family sep colon item : Token}
    (head : d.header.words = "codes" :: family.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") :
    reference none family (sep::colon::item::tail) =
      some ⟨family.text,item.text,if masked item.text tail then 5 else 3,masked item.text tail⟩ := by
  simp only [reference,label,unjoinedLabel (added head ok).1.1,syntax₁,syntax₂]
  simp [masked]
  split <;> simp_all

private theorem member_name (h : Has raw key i) : key ≠ "*" ∧ key ≠ "[" := by
  obtain ⟨_,⟨_,_,read⟩,entry⟩ := h
  have plain := ((read.legal Indexed.empty.legal).bounds _ entry).1
  constructor <;> intro eq <;> subst key
  · exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '*') plain.1
  · exact (by unfold Grammar.Lexical.Initial; decide : ¬ Grammar.Lexical.Initial '[') plain.1

theorem fragment_tag {d : Vive.Source.Declaration} (head : d.header.words = "codes" :: f :: opts)
    (ok : Codes.add prior d = .ok cs) (hit : Has (names d.body) key i)
    (fits : mask = true → i < 64) :
    fragment cs path pre t f key mask = .ok [token t (if mask then 1 <<< i else i)] := by
  obtain ⟨g,scope,_⟩ := family head ok
  have value : g.byName[key]? = some i := by simpa [lookup,scope] using (tag head ok ..).mpr hit
  cases mask <;> simp_all [fragment,member_name hit]

/-- A qualified name or its bit mask becomes one word at the original token location. -/
theorem substitute {d : Vive.Source.Declaration} {family sep colon item : Token}
    (head : d.header.words = "codes" :: family.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (member : Has (names d.body) item.text i)
    (mode : masked item.text tail = mask) (fits : mask = true → i < 64)
    (rest : Rewrite cs path [token family (if mask then 1 <<< i else i)]
      (if mask then tail.drop 2 else tail) result) :
    (cs.resolve path (family::sep::colon::item::tail).toArray).map Array.toList = result := by
  apply (resolve_iff ..).mpr
  have ref := written (tail := tail) (item := item) head ok syntax₁ syntax₂
  rw [mode] at ref
  apply RewriteFrom.named ref (fragment_tag head ok member fits)
  cases mask <;> simpa [(member_name member).2] using rest

/-- An unrecognized member fails before processing the suffix. -/
theorem missing {d : Vive.Source.Declaration} {f sep colon item : Token}
    (head : d.header.words = "codes" :: f.text :: opts) (ok : Codes.add prior d = .ok cs)
    (syntax₁ : sep.text = ":") (syntax₂ : colon.text = ":") (plain : item.text ≠ "*")
    (absent : ∀ i, ¬ Has (names d.body) item.text i) :
    (cs.resolve path (f::sep::colon::item::tail).toArray).map Array.toList = unknown path f f.text item.text := by
  obtain ⟨g,scope,_⟩ := family head ok
  have none_ : g.byName[item.text]? = none := by
    cases read : g.byName[item.text]? with
    | none => rfl
    | some i => exact (absent i ((tag head ok ..).mp (by simp [lookup,scope,read]))).elim
  apply (resolve_iff ..).mpr
  apply RewriteFrom.invalid (written head ok syntax₁ syntax₂)
  simp [fragment,scope,plain,none_,unknown,Vive.Surface.failAt]

/-- A whole-family fragment in a membership expression denotes exactly the
    assigned tags in the declaration, including explicit decreasing tags. -/
theorem wildcard {d : Vive.Source.Declaration} {pre : List Token}
    (head : d.header.words = "codes" :: f :: opts) (ok : Codes.add prior d = .ok cs)
    (position : pre.getLast?.any (·.text == "in")) :
    ∃ form : Test, form.fits ∧ fragment cs path pre t f "*" = .ok (form.tokens t.toSite).toList ∧
      ∀ i, form.accepts i ↔ ∃ key, Has (names d.body) key i := by
  obtain ⟨_,scope,group⟩ := family head ok
  obtain ⟨form,fits,emitted,equivalent⟩ := group.membership t.toSite
  exact ⟨form,fits,by simp [fragment,scope,position,emitted],equivalent⟩

end ViveProofs.Codes
