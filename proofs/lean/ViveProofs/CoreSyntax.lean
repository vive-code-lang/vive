-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Resolved.Header
import ViveProofs.CoreSyntax.Body.Position
import ViveProofs.CoreSyntax.Body.Internal

/-!
# Physical Core syntax

For C-LEX-001, `CoreSyntax.physicalLine` gives the unique line boundary
and source intervals whose spellings the module reader sees. Its
`Tokens` derivation determines where a word ends, including quotes,
escapes and nested angle brackets. `Unicode.physicalLine_iff` gives the corresponding
character grammar and token spellings. `Header.parse_line_iff` relates these tokens
to the ordinary procedure header. `Resolved.declared_source` covers ordinary
and trusted provider frames through resolution of argument roles and both
typed exits. `Header.foreignBinding_iff` describes the provider modifiers.
`Body.read_positions` maps authored labels to instruction positions after
physical statement expansion. `Body.finished` gives the source label order,
uniqueness, bounds and preservation of the resolved header.
-/
