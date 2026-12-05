-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Spans
import ViveProofs.Grammar.Lexer.Classes
import ViveProofs.Grammar.Lexer.Bytes
import ViveProofs.Grammar.Lexer.ParserInput

/-!
# Surface lexical semantics

`lex_iff` and `lexMixed_iff` characterize the production token streams
and errors by a maximal-prefix judgment over Unicode scalars. The mixed
profile adds quoted operands, hash comments and two physical marks.
Both profiles recognize complete decimal fractions and exponents.
`lexMixed_of_lex` proves that every successful ordinary scan yields
the same tokens and positions in the mixed profile. Quoted operands
retain their original escape sequences
for the literal reader. `lex_located` and `lexMixed_located` give the
source span of each token and the exact final position. `bytes_iff`
and `sentence_bytes_iff` start from the UTF-8 bytes read from disk.
-/
