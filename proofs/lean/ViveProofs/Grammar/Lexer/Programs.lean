-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Modules
import ViveProofs.Grammar.Lexer.Locations

/-! Interpret the EBNF directly on source text. The scalar judgment
    determines the token spellings and coordinates before the chosen
    derivation applies layout or type-closing conventions. -/
namespace ViveProofs.Grammar.Lexer
open Vive.Surface (Site Token)

/-- The mixed lexer supplies both braced frame and logical modules. -/
def mixed : Profile → Bool
  | .value => false
  | .mixed | .logical => true

theorem profile_iff (profile : Profile) :
    profile.lex path text = .ok ts ↔ Scan (mixed profile) path (.atPosition 1 1) text.toList (.ok ts.toList) := by
  cases profile
  · exact lex_ok_iff
  · exact lexMixed_ok_iff
  · exact lexMixed_ok_iff

def eof (text : String) : Token := (advance (.atPosition 1 1) text.toList).token "<eof>"

/-- A sentence has a complete derivation over the maximal lexemes read
    from the original Unicode source. Only the final marker is removed. -/
def Syntax (g : Rules) (rule path text : String) (profile := Profile.ofText text) : Prop :=
  ∃ body, Scan (mixed profile) path (.atPosition 1 1) text.toList (.ok (body ++ [eof text])) ∧
    profile.Derivation g (.ref rule) body

theorem sentence_iff :
    Grammar.Sentence g rule path text profile ↔ Syntax g rule path text profile := by
  constructor
  · rintro ⟨ts, ok, _, accepted⟩
    have h := (profile_iff profile).mp ok
    obtain ⟨body, eq, _⟩ := h.locations
    exact ⟨body, by rw [eq] at h; exact h, by simpa [eq] using accepted⟩
  · rintro ⟨body, h, accepted⟩
    let ts := (body ++ [eof text]).toArray
    refine ⟨ts, (profile_iff profile).mpr h, ?_, ?_⟩
    · simp [ts, eof, Site.token]
    · simpa [ts] using accepted

end ViveProofs.Grammar.Lexer
