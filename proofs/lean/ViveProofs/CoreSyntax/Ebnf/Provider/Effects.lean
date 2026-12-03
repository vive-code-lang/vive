-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Provider.Shapes
import ViveProofs.CoreSyntax.Ebnf.Framed
import ViveProofs.CoreSyntax.Physical.Provider.Syntax
import ViveProofs.Grammar.Lexer.Classes

/-! The qualified label and named subject form one packed
    physical word, with an optional mode after the colon. -/
namespace ViveProofs.CoreSyntax.Ebnf.Provider
open Physical.Provider (Label Targets Syntax)
open Grammar.Rule (ref)

private theorem tag (h : Label s) : Packed g label s := by
  obtain ⟨_,ns,parts,names⟩ := h
  have eq : String.intercalate "." ns = s := parts.join
  rw [←eq]
  exact Packed.list "." parts.nonempty (fun _ m => Packed.name (Grammar.Lexer.name_hyphen (names _ m)))

private theorem subjects (h : Targets s) : Packed g subject s := by
  cases h with
  | @single n words nm =>
    have same : n = s := words.join
    rw [←same]
    simpa using (Packed.name nm).seq Packed.absent
  | @pair n flag words nm mode =>
    have same : n ++ ":" ++ flag = s := words.join
    rw [←same,String.append_assoc]
    exact (Packed.name nm).seq ((Packed.lit ":").seq (Packed.name mode)).present

theorem Rules.effectSpec (r : Rules g) (h : Syntax s) : Packed g (ref "provider-spec") s := by
  rcases h with rfl | ⟨l,b,⟨parts,h⟩,args⟩
  · exact (Packed.lit "pure").grant (r.forms _ _ (by simp [shapes]))
  have eq : l ++ "@" ++ b = s := parts.join
  rw [←eq,String.append_assoc]
  exact ((tag h).seq ((Packed.lit "@").seq (subjects args))).grant (r.forms _ operands (by simp [shapes]))

def ValidEffect (eff : Option (Bool × String)) := ∀ pair, eff = some pair → Syntax pair.2

theorem Rules.effects (r : Rules g) (h : ValidEffect eff) :
    Written g (.optional (ref "provider-effect")) (Header.effectWords eff) := by
  cases eff with
  | none => exact Written.absent
  | some pair =>
    obtain ⟨flag,s⟩ := pair
    have token := Written.whole (r.effectSpec (h _ rfl))
    cases flag
    · exact (((Written.lit "effect").seq token).grant (r.forms _ (withEffect "effect") (by simp [shapes]))).present
    · exact (((Written.lit "nowait").seq token).grant (r.forms _ (withEffect "nowait") (by simp [shapes]))).present

end ViveProofs.CoreSyntax.Ebnf.Provider
