-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.ExpressionSyntax

/-!
# Production Surface parsing

`forward.expression`, `forward.statement` and `forward.block` prove
that successful reads preserve the token array, source path and scope
and move the cursor forward. `reference_iff` and `typeRef_iff` specify
qualified names and types with their original source locations.

`lexed_expression_iff` identifies the ordinary expression parser with
an inductive syntax over located tokens. It determines primary forms,
calls, match values, postfix selectors, comparison grouping, all binary
levels in S-EXPR-001 and the exact ending cursor. The block inside a
spawned task is parameterized by its production read. `Expression.syntax`
projects the result onto the named expression production of an EBNF
supplying `expressionShapes` and a corresponding judgment for blocks.
-/
