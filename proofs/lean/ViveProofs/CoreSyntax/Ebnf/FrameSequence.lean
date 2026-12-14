-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.FrameClause

/-! Expand a physical field word into EBNF terminals at its colon. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Grammar.Rule (ref)

namespace FrameRules

def unpack (word : String) := match word.splitOn ":" with
  | name :: suffix => if suffix.isEmpty then [name] else [name,":",":".intercalate suffix]
  | [] => []

private theorem balanced (spelt : FieldWords ts f) : unpack (pack ts) = ts := by
  rcases spelt with ⟨valid,⟨rfl,_⟩ | ⟨ty,rfl,_,_⟩⟩
  · have parts := (Text.splitOn_one f.name ':').mpr ⟨rfl,Schemas.no_colon valid⟩
    rw [unpack,pack_one,show f.name.splitOn ":" = [f.name] from parts]; rfl
  · have full : ty.splitOn ":" ≠ [] := ((Text.splitOn_iff ty ':').mp rfl).nonempty
    simp [unpack,tag,Schemas.split_typed valid,full,Text.Pattern.joined]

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

