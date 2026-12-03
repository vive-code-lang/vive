-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Ordered.Runtime.Model

/-! Read both complete helper definitions. Parse scalar expressions
through the ordinary C reader. Each switch arm ends in a break and
continues into the parsed suffix of the count function. -/
namespace Vive.C.Scalar.Ordered.Runtime.Parser
open Vive.C.Views.Runtime (Body)
open Vive.Core.IR (WordRelation)

private def expand : Token → Token
  | .name "UINT64_MAX" => .unsigned (2^64-1)
  | token => token

private def consume (text : String) (tokens : Tokens) : Option Tokens := do
  let shape ← Lexer.tokenize text
  guard (tokens.take shape.length == shape)
  return tokens.drop shape.length

private def function_ (header name params : String) : Option Tokens := do
  let text ← Header.source (fun _ => none) header name "bool"
  let tokens ← Lexer.tokenize text
  let body ← consume ("static inline bool " ++ name ++ "(" ++ params ++ ") {") tokens
  return body.map expand

private def expr := Scalar.Parser.expression {}

private inductive Chain where
  | done
  | ret (e : Expr)
  | bind (p : Place) (v : Expr) (more : Chain)
  | branch (test : Expr) (yes next : Chain)

private def follow (tail : Option Body) : Chain → Option Body
  | .done => tail
  | .ret e => some (.ret e)
  | .bind p v next => do return .bind p .word v (← follow tail next)
  | .branch test yes next => do
    let rest ← follow tail next
    return .branch test (← follow (some rest) yes) rest

private def assignment : Tokens → Option ((Place × Expr) × Tokens)
  | .symbol "++" :: .name "k" :: .symbol ";" :: tail =>
    some ((.name "k",.binary .add (.load (.outer (.name "k"))) (.literal .int 1)),tail)
  | ts => do
    let (place,ts) ← match ts with
      | .name "uint64_t" :: .name "distance" :: .symbol "=" :: ts => some (Place.name "distance",ts)
      | _ => do
        let (.outer p,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
        guard (p == .name "k" || p == output "count" || p == output "value")
        pure (p,ts)
    let (value,.symbol ";" :: ts) ← expr ts | none
    return ((place,value),ts)

private def chain : Nat → Tokens → Option (Chain × Tokens)
  | _,ts@(.name "break" :: _) | _,ts@(.symbol "}" :: _) => some (.done,ts)
  | _,.name "return" :: ts => do
    let (value,.symbol ";" :: ts) ← expr ts | none
    return (.ret value,ts)
  | k+1,.name "if" :: .symbol "(" :: ts => do
    let (test,.symbol ")" :: ts) ← expr ts | none
    let (yes,rest) ← match ts with
      | .symbol "{" :: ts => do
        let (yes,.symbol "}" :: rest) ← chain k ts | none
        pure (yes,rest)
      | .name "return" :: _ => chain k ts
      | _ => none
    let (next,rest) ← chain k rest
    return (.branch test yes next,rest)
  | k+1,ts => do
    let ((p,v),ts) ← assignment ts
    let (next,ts) ← chain k ts
    return (.bind p v next,ts)
  | 0,_ => none

private def finish (ts : Tokens) : Option Body := do
  let (body,[.symbol "}"]) ← chain ts.length ts | none
  follow none body

private def arms : Nat → Tokens → Option (List (WordRelation × Body) × Body)
  | _,.symbol "}" :: ts => do return ([],← finish ts)
  | k+1,.name "case" :: .name tag :: .symbol ":" :: ts => do
    let rel ← relation tag
    let (body,.name "break" :: .symbol ";" :: ts) ← chain ts.length ts | none
    let (more,suffix) ← arms k ts
    guard ((more.lookup rel).isNone)
    return ((rel,← follow (some suffix) body)::more,suffix)
  | _,_ => none

private def enum_ (header : String) : Option Unit := do
  let tag := "enum vv_loop_relation {"
  let lines := (header.splitOn "\n").dropWhile (· != tag)
  let (decl,_::_) := lines.span (· != "};") | none
  let tokens ← Lexer.tokenize (String.intercalate "\n" decl)
  let rest ← consume (tag ++ " VV_LOOP_LT, VV_LOOP_LE, VV_LOOP_GT, VV_LOOP_GE, VV_LOOP_EQ, VV_LOOP_NE") tokens
  guard rest.isEmpty

def library (header : String) : Option Library := do
  enum_ header
  let offset ← function_ header "vv_loop_offset"
    "uint64_t base, bool negative, uint64_t offset, uint64_t *value"
  let count ← function_ header "vv_loop_count"
    ("uint64_t start, uint64_t limit, bool down, uint64_t step, bool negative_phase, uint64_t phase, " ++
      "enum vv_loop_relation test, bool post, uint64_t *count")
  let cases ← consume
    ("uint64_t first, k = 0; if (!vv_loop_offset(start,negative_phase,phase,&first)) return false; " ++
      "switch (test) {") count
  let (choices,_) ← arms cases.length cases
  return ⟨← finish offset,choices⟩

end Vive.C.Scalar.Ordered.Runtime.Parser
