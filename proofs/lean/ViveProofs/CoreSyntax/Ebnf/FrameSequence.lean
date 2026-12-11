-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameClause

/-! Expand a physical field word into EBNF terminals at its colon. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar.Rule (ref)

namespace FrameRules

def unpack (word : String) := (word.splitOn ":").intersperse ":"

private theorem balanced (spelt : FieldWords ts f) : unpack (pack ts) = ts := by
  have clean := spelt.1.excludes (c := ':') (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide)
  rcases spelt.2 with ⟨rfl,_⟩ | rfl
  · have parts : f.name.splitOn ":" = [f.name] := (Text.splitOn_one _ ':').mpr ⟨rfl,clean⟩
    rw [unpack,pack_one,parts]; rfl
  · have parts : (pack [f.name,":",Schemas.kind f.kind]).splitOn ":" = [f.name,Schemas.kind f.kind] :=
      (Text.splitOn_two _ ':').mpr ⟨by simp [pack],clean,by cases f.kind <;> decide⟩
    rw [unpack,parts]; rfl

def Place (word : String) := ∃ f, Schemas.Spells word f

theorem place_iff (r : FrameRules g) : Accepts g (ref "field") ts ↔ ∃ w, Place w ∧ ts = unpack w := by
  rw [field_iff r]
  constructor
  · rintro ⟨f,words⟩
    exact ⟨pack ts,⟨f,packed.mp ⟨ts,words,rfl⟩⟩,(balanced words).symm⟩
  · rintro ⟨w,⟨f,valid⟩,rfl⟩
    obtain ⟨_,words,rfl⟩ := packed.mpr valid
    exact ⟨f,by rw [balanced words]; exact words⟩

end FrameRules
end ViveProofs.CoreSyntax.Ebnf

