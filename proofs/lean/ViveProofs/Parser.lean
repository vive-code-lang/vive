-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Infix

/-!
# Production Surface parsing

`forward.expression`, `forward.statement` and `forward.block` prove
that every successful read preserves its token array, source path and
scope and moves its cursor only forward. `Infix.parse_iff` gives a
declarative tree for binary grouping and the exact stopping boundary of
an ordinary value expression. It treats each prefix and its postfixes
as one operand. Parentheses make their interior a new grouping context.
-/
