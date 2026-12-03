-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Spans

/-!
# Physical Core syntax

For C-LEX-001, `CoreSyntax.physicalLine` gives the unique line boundary
and source intervals whose spellings the module reader sees. Its
`Tokens` derivation determines where a word ends, including quotes,
escapes and nested angle brackets. This grammar applies before header
and instruction parsing. Surface expressions use a separate lexer.
-/
