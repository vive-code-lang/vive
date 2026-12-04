-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Composition.SurfaceRegion.Language
import ViveProofs.CoreSyntax.Embedded.Source
import ViveProofs.Grammar.Lexer.Locations

/-! A module retained by the production loader includes the
    captured code and its actual token array. The paired block
    query examines exactly those tokens through their final EOF. -/
namespace ViveProofs.CoreSyntax.Composition.SurfaceRegion
open Grammar (Closed)

theorem scanned (ts : Array Vive.Surface.Token) (h : Grammar.Lexer.Scan m path (.atPosition n 1) code.toList (.ok ts.toList)) :
    Language sg path n m code ↔ (profile m).Derivation sg (.ref (rule m)) ts.toList.dropLast := by
  have lex : (profile m).lex path code n = .ok ts := by
    cases m
    · exact Grammar.Lexer.lex_ok_iff.mpr h
    · exact Grammar.Lexer.lexMixed_ok_iff.mpr h
  have eof : ts.back?.map (·.text) = some "<eof>" := by
    cases m
    · exact Grammar.Lexer.lex_back lex
    · exact Grammar.Lexer.lexMixed_back lex
  constructor
  · rintro ⟨_,read,_,d⟩; cases Except.ok.inj (read.symm.trans lex); exact d
  · intro d; exact ⟨ts,lex,eof,d⟩

theorem retained_frame (c : Closed sg)
    (read : Vive.Source.embeddedBodies text file env = .ok (module,saved))
    (hit : (d,ts,records) ∈ saved.frames.toList) :
    ∃ hd r src last code, Embedded.AtRows text file d ts hd r ∧ Text.Suffix text r.after.byte src ∧
      Embedded.Capture r src true last code ∧
      (test sg file r.number true code ↔ Grammar.Angles.Derives sg Grammar.Lexical.vocabulary (.ref "frame-block") ts.toList.dropLast) := by
  obtain ⟨hd,r,h⟩ := Embedded.atRows read hit
  obtain ⟨src,last,code,start,area,tokens⟩ := h.input.input
  exact ⟨hd,r,src,last,code,h,start,area,(test_iff c).trans (scanned ts tokens)⟩

end ViveProofs.CoreSyntax.Composition.SurfaceRegion
