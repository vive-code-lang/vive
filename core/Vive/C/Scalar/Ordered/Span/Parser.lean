-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Span.Model
import Vive.C.Scalar.Ordered.Runtime.Parser

/-! Read the complete helper, including its parameter list, each
    early return, the arguments and destination of the nested call,
    and the expression returned after the final guard. -/
namespace Vive.C.Scalar.Ordered.Span.Parser
open Header (consume)

private def expr := Scalar.Parser.expression {}

private def condition (ts : Tokens) : Option (Expr × Tokens) := do
  let (cond_,.symbol ")" :: rest) ← expr (← consume "if (" ts) | none
  return (cond_,rest)

private def early (yes : Bool) (ts : Tokens) : Option (Expr × Tokens) := do
  let (cond_,ts) ← condition ts
  return (cond_,← consume (if yes then "return true;" else "return false;") ts)

private def params :=
  "uint64_t count, uint64_t extent, uint64_t width, uint64_t base, bool subtract_base, uint64_t scale, " ++
  "bool subtract_offset, uint64_t offset, bool down, uint64_t step"

private def initial (tokens : Tokens) : Option (Expr × Expr × Expr × Expr × Tokens) := do
  let (empty,ts) ← early true tokens
  let (subtract,ts) ← condition (← consume "uint64_t first;" ts)
  let (invalid,ts) ← early false (← consume "{" ts)
  let (first,ts) ← expr (← consume "first =" ts)
  return (empty,subtract,invalid,first,ts)

private def positive (ts : Tokens) : Option (Expr × Expr × Expr × Expr × Tokens) := do
  let (overflow,ts) ← early false (← consume "; } else {" ts)
  let (start,.symbol "," :: ts) ← expr (← consume "if (!vv_loop_offset(" ts) | none
  let (sign,.symbol "," :: ts) ← expr ts | none
  let (offset,ts) ← expr ts
  let ts ← consume ", &first)) return false; }" ts
  return (overflow,start,sign,offset,ts)

def read (header : String) : Option Function := do
  let tokens ← Runtime.Parser.function_ header "vv_loop_span" params
  let (empty,subtract,invalid,first,ts) ← initial tokens
  let (overflow,start,sign,offset,ts) ← positive ts
  let finish ← Runtime.Parser.finish ts
  return ⟨empty,subtract,invalid,first,overflow,start,sign,offset,finish⟩

end Vive.C.Scalar.Ordered.Span.Parser
