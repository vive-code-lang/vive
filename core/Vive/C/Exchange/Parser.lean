-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Assignments

/-! One guard, a typed sequence of assignments, and both edges. The
reverse loop checks its exact initialization, test and increment. -/
namespace Vive.C.Exchange.Parser
open Scalar (Tokens)
open Scalar.Header (consume)
open Compaction (jump place)

private def expr := Scalar.Parser.expression {}

private def contains (ts : Tokens) : Option (Condition × Tokens) := do
  let .name fn :: ts := ts | none
  let (store,ts) ← place (← consume "(&" ts)
  let (i,ts) ← expr (← consume "," ts)
  return (.present fn store i,← consume ")" ts)

private def condition (ts : Tokens) : Option (Condition × Tokens) :=
  contains ts <|> (expr ts).map (fun (test,rest) => (.compare test,rest))

private def guard_ (ts : Tokens) : Option (Condition × String × Tokens) := do
  let (c,ts) ← condition (← consume "if (!(" ts)
  let (no,tail) ← jump (← consume "))" ts)
  return (c,no,tail)

private def reverse (ts : Tokens) : Option (Body × Tokens) := do
  let (lo,ts) ← expr (← consume "{ size_t lo =" ts)
  let (n,ts) ← expr (← consume ", n =" ts)
  let (body,tail) ← parts (← consume "; for (size_t k = 0; k < n / 2; ++k) {" ts)
  return (.reverse lo n body,← consume "} }" tail)

private def transfer (ts : Tokens) : Option (Body × Tokens) :=
  reverse ts <|> (parts ts).map (fun (ops,rest) => (.single ops,rest))

def statement (ts : Tokens) (types : Resources.Types := []) : Option (Block × Tokens) := do
  let (checked,no,ts) ← guard_ ts
  let (ops,ts) ← product types ts <|> transfer ts
  let (yes,tail) ← jump ts
  return (⟨checked,ops,yes,no⟩,tail)

def packet (types : Resources.Types) (tokens : Tokens) : Option Block := do
  let (op,[]) ← statement tokens types | none
  return op

end Vive.C.Exchange.Parser
