-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Types.NameArgs
import ViveProofs.CoreSyntax.Ebnf.Words

/-! In declaration position a generic name binds parameters,
    while in reference position it applies a constructor to types.
    Both spellings occupy one physical token. -/
namespace ViveProofs.CoreSyntax.Ebnf
open Vive.Core (declaredProc nameArg)

theorem isOk_iff (r : Except ε α) : r.isOk ↔ ∃ x, r = .ok x := by
  cases r <;> simp [Except.isOk, Except.toBool]

def Generic (s : String) :=
  (∃ n args, Types.NameArgs s n args) ∨ ∃ d, Types.Declaration s d

theorem genericWord (s : String) : vocabulary.token "GENERIC-NAME" s ↔ Generic s := by
  simp only [vocabulary, Bool.or_eq_true, isOk_iff, Prod.exists,
    Types.nameArgs_iff, Types.declaredProc_iff, Generic]

theorem generic_iff : Accepts g (.token "GENERIC-NAME") ws ↔ ∃ text, ws = [text] ∧ Generic text := by
  constructor
  · intro h
    cases h with | token t => exact ⟨_,rfl,(genericWord _).mp t⟩
  · rintro ⟨_,rfl,h⟩
    exact .token ((genericWord _).mpr h)

end ViveProofs.CoreSyntax.Ebnf
