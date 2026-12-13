-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Spans
import ViveProofs.Grammar.Lexer.Classes
import ViveProofs.Grammar.Lexer.Bytes
import ViveProofs.Grammar.Lexer.Programs

/-!
# Surface lexical semantics

`lex_iff` characterizes the production scanner by a maximal-prefix
judgment over Unicode scalars. It includes quoted operands, line and
block comments, and complete decimal fractions and exponents. Quoted
operands retain their escape sequences for the literal reader.
`lex_located` gives the source span of each token and the exact final
position. `bytes_iff` and `sentence_bytes_iff` start from UTF-8 bytes.
-/
