-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Control
import Vive.Surface.Frame.Expressions.Store

/-! Framed expression lowering.

Binding infers types without evaluating operands. Lower connects the value and
call emitters through Evaluator. Stores and structured controls use the same
typed operands, coordinate capture and refusal edges as value expressions. -/
