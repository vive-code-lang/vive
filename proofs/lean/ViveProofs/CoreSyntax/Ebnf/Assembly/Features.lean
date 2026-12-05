-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Step

/-! Toolchain targets accept bare feature macros. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Physical.Assembly (Requirement)
open Grammar.Lexical (Name)

theorem bare (valid : Name word) : Requirement arch word (.compiler word none) := by
  apply Requirement.compiler _ valid
  exact .last (valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide))

theorem plain (h : Requirement (.targetMacro n) word f) : Name word := by
  cases h with
  | compiler parts valid =>
    have e := parts.join
    exact (show _ = word from e) ▸ valid

end ViveProofs.CoreSyntax.Ebnf.Assembly
