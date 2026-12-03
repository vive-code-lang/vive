-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Header
import ViveProofs.Text.Encoding

/-!
# Physical Core syntax

For C-LEX-001, `CoreSyntax.physicalLine` gives the unique line boundary
and source intervals whose spellings the module reader sees. Its
`Tokens` derivation determines where a word ends, including quotes,
escapes and nested angle brackets. `Header.parse_line_iff` relates these tokens
to the ordinary procedure header. `Resolved.from_line` continues
through resolution of argument roles and both typed exits. Surface expressions use a separate lexer.
-/
