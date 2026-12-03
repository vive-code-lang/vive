-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Logical.Certificate

/-!
# Production Surface parsing

`forward.expression`, `forward.statement` and `forward.block` prove
that successful reads preserve the token array, source path and scope
and move the cursor forward. `reference_iff` and `typeRef_iff` specify
qualified names and types with their original source locations.

`value_iff`, `statement_iff` and `block_iff` equate the ordinary
production readers with an inductive grammar over located tokens.
It determines the AST, all binary levels in S-EXPR-001, collected
calls, statement heads and the ending cursor. `parseBody_source_iff`
connects the standalone reader to the scalar scanner and the unique
final marker. `parseBody_syntax` derives the block production for the
whole sequence of scanned tokens preceding that marker.

`Logical.lexed_value_iff` includes logical ownership operators, rest
arguments, conditional values, specialized calls and membership tests.
`Applications.Candidate.balanced` fixes the angle depth of every
prefix of a specialized callee.

`expression_syntax`, `statement_syntax` and `block_syntax` project the
entire consumed segment onto its named production in any EBNF supplying
`statementShapes`. Their premises require ordinary mode, plain names
in the value scope, and the operator table and decimal spellings the
lexer guarantees. `Decimals.iff` identifies the parser’s decimal
marker with the FLOAT class at every token position.

`Logical.mixed_syntax` projects logical expressions onto the EBNF with
marked angle closers under the lexical conditions in `LexicalInput`
and an unshadowed-spawn exclusion. `Logical.value_syntax` permits a
spawned block with its own ordinary grammar derivation. `Logical.certify`
checks the lexical conditions on a standalone mixed source and returns
its scalar scan, exact AST and complete logical-value derivation.
-/
