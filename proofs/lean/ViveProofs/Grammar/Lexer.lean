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
The mixed scanner recognizes decimal fractions and exponents as numeric
tokens. The ordinary scanner leaves their suffixes as separate tokens. Quoted operands retain their original escape sequences
for the literal reader. `lex_located` and `lexMixed_located` give the
source span of each token and the exact final position. `bytes_iff`
and `sentence_bytes_iff` start from the UTF-8 bytes read from disk.
-/
