-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime.Model
import Vive.C.Scalar.Header.Control

/-! Read both complete helper definitions. Parse scalar expressions
through the ordinary C reader. Each switch arm ends in a break and
continues into the parsed suffix of the count function. -/
namespace Vive.C.Scalar.Ordered.Runtime.Parser
open Vive.C.Views.Runtime (Body)
open Vive.Core.IR (WordRelation)

open Header (consume functionTokens)

private def expr := Scalar.Parser.expression {}

/-- A break resumes the common suffix. A function must return
    even when no suffix is available. -/
private abbrev Chain := Option Body → Option Body

private def assign (p : Place) (v : Expr) (rest : Chain) : Chain :=
  fun tail => (rest tail).map (.bind p .word v)

private def branch (test : Expr) (yes next : Chain) : Chain := fun tail => do
  let rest ← next tail
  return .branch test (← yes (some rest)) rest

private def assignment : Read (Chain → Chain) := do
  if ← Read.accept "++k;" then
    return assign (.name "k") (.binary .add (.load (.outer (.name "k"))) (.literal .int 1))
  let p ← if ← Read.accept "uint64_t distance =" then pure (Place.name "distance") else do
    let p ← Read.object <* Read.skip "="
    guard (p == .name "k" || p == output "count" || p == output "value")
    pure p
  return assign p (← expr <* Read.skip ";")

private def grammar : Header.Control Chain :=
  ⟨expr,assignment,fun v _ => some (.ret v),branch,some id⟩

def finish (ts : Tokens) : Option Body := do
  let (body,[.symbol "}"]) ← grammar.read ts | none
  body none

private def arms : Nat → Tokens → Option (List (WordRelation × Body) × Body)
  | _,.symbol "}" :: ts => do return ([],← finish ts)
  | k+1,.name "case" :: .name tag :: .symbol ":" :: ts => do
    let rel ← relation tag
    let (body,.name "break" :: .symbol ";" :: ts) ← grammar.read ts | none
    let (more,suffix) ← arms k ts
    guard ((more.lookup rel).isNone)
    return ((rel,← body (some suffix))::more,suffix)
  | _,_ => none

def library (header : String) : Option Library := do
  Header.layout header "enum vv_loop_relation {"
    "VV_LOOP_LT, VV_LOOP_LE, VV_LOOP_GT, VV_LOOP_GE, VV_LOOP_EQ, VV_LOOP_NE" "};"
  let offset ← functionTokens header "vv_rt_loop_offset"
    "uint64_t base, bool negative, uint64_t offset, uint64_t *value"
  let count ← functionTokens header "vv_rt_loop_count"
    ("uint64_t start, uint64_t limit, bool down, uint64_t step, bool negative_phase, uint64_t phase, " ++
      "enum vv_loop_relation test, bool post, uint64_t *count")
  let cases ← consume
    ("uint64_t first, k = 0; if (!vv_rt_loop_offset(start,negative_phase,phase,&first)) return false; " ++
      "switch (test) {") count
  let (choices,_) ← arms cases.length cases
  return ⟨← finish offset,choices⟩

end Vive.C.Scalar.Ordered.Runtime.Parser
