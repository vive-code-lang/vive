-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Physical.Assembly.Step

/-! Non-x86 targets accept bare feature macros. The x86 reader also
    recognizes CPUID coordinates and compiler CPU queries. -/
namespace ViveProofs.CoreSyntax.Ebnf.Assembly
open Physical.Assembly (Requirement)
open Grammar.Lexical (Name)

theorem bare (valid : Name word) : Requirement arch word (.compiler word none) := by
  apply Requirement.compiler _ valid
  exact .last (valid.excludes (by unfold Grammar.Lexical.Subsequent Grammar.Lexical.Initial; decide))

theorem plain (other : arch ≠ .x86_64) (h : Requirement arch word f) : Name word := by
  cases h with
  | compiler parts valid =>
    have e := parts.join
    exact (show _ = word from e) ▸ valid
  | cpuid | query => contradiction

end ViveProofs.CoreSyntax.Ebnf.Assembly
