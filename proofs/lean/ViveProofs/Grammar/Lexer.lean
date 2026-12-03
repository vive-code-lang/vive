-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Lexer.Spans
import ViveProofs.Grammar.Lexer.Programs
import ViveProofs.Grammar.Lexer.ParserInput

/-!
# Surface lexical semantics

`lex_iff` and `lexMixed_iff` characterize the production token streams
and errors by a maximal-prefix judgment over Unicode scalars. The mixed
profile adds quoted operands, hash comments and two physical marks.
The production scanners split decimal fractions and exponents into
several tokens. Quoted operands retain their original escape sequences
for the literal reader. `lex_located` and `lexMixed_located` give the
source span of each token and the exact final position.
-/
