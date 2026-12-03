-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Infix
import ViveProofs.Parser.Type

/-!
# Production Surface parsing

`forward.expression`, `forward.statement` and `forward.block` prove
that every successful read preserves its token array, source path and
scope and moves its cursor only forward. `reference_iff` and `typeRef_iff` specify qualified names and type
references with their source locations. `Infix.parse_iff` gives a
declarative tree for binary grouping and the exact stopping boundary of
an ordinary value expression. It treats each prefix and its postfixes
as one operand. `Infix.lexed_iff` uses the explicit S-EXPR-001 table
for every input array supplied by the lexer.
-/
