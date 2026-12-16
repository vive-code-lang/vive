-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Assignments
import Vive.C.Compaction.Parser

/-! One guard, a typed sequence of assignments, and both edges. The
reverse loop checks its exact initialization, test and increment. -/
namespace Vive.C.Exchange.Parser
open Scalar (Tokens)
open Read (after skip arg load)
open Compaction (jump)

private def contains : Read Condition := do
  let fn ← Read.named
  let store ← after "(&" load
  let i ← arg ","
  skip ")"
  return .present fn store i

private def reverse : Read Body := do
  let lo ← arg "{ size_t lo ="
  let n ← arg ", n ="
  let ops ← after "; for (size_t k = 0; k < n / 2; ++k) {" parts
  skip "} }"
  return .reverse lo n ops

private def block (types : Resources.Types) : Read Block := do
  skip "if (!("
  let checked ← contains <|> Condition.compare <$> Scalar.Parser.expression {}
  let no ← after "))" jump
  if let some (ty,ops) ← optional (product types) then return ⟨checked,ops,← jump,no,some ty⟩
  let ops ← reverse <|> Body.single <$> parts
  return ⟨checked,ops,← jump,no,none⟩

def statement (ts : Tokens) (types : Resources.Types := []) := block types ts

def packet (types : Resources.Types) := Read.complete (block types)

end Vive.C.Exchange.Parser
