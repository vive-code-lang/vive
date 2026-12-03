-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Worker.Parser.Expressions
import Vive.C.Mapped.Worker.Types

namespace Vive.C.Mapped.Body.Parser
open Scalar (Tokens)

private def comparison (vs : Vars) (e : Scalar.Expr) : Option Test := do
  let .binary op x y := e | none
  let cmp ← match op with
    | .eq => some Vive.Core.IR.Cmp.eq
    | .lt => some .lt
    | .le => some .le
    | _ => none
  let a ← operand vs x
  let b ← operand vs y
  if let (.eq,.reg i,.reg j) := (cmp,a,b) then
    if vs.type? i == some .flag then return .flagEq i j
  return .cmp cmp a b

private def extent (vs : Vars) : Scalar.Expr → Option Nat
  | .load (.outer (.field p "len")) => vs.id? p
  | _ => none

private def text (vs : Vars) (ts : Tokens) : Option (Test × Tokens) := do
  let (lens,.symbol "&&" :: .symbol "(" :: .symbol "!" :: ts) := ts.span (· != .symbol "&&") | none
  let (.binary .eq x y,[]) ← Scalar.Parser.expression {} lens | none
  let a ← extent vs x
  let b ← extent vs y
  let (size,.symbol "||" :: .symbol "!" :: .name "memcmp" :: .symbol "(" :: ts) := ts.span (· != .symbol "||") | none
  let (n,[]) ← part vs "len" size | none
  let (first,.symbol "," :: ts) ← part vs "data" ts | none
  let (other,.symbol "," :: ts) ← part vs "data" ts | none
  let (count,.symbol ")" :: .symbol ")" :: .symbol ")" :: rest) ← part vs "len" ts | none
  guard (a == n && a == first && b == other && a == count)
  return (.equal a b,rest)

private def branch (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if let some (test,tail) := text vs ts then
    let (y,tail) ← Scalar.Parser.jump tail
    let (n,tail) ← Scalar.Parser.jump tail
    return (.branch test y n,tail)
  let (test,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (target,ts) ← Scalar.Parser.jump ts
  if let .unary .logicalNot (.binary .lt idx size) := test then
    let (dst,.item src elem i,next,rest) ← assign vs ts | none
    guard ((← operand vs idx) == i && (← extent vs size) == src)
    return (.get dst src elem i next target,rest)
  let (other,rest) ← Scalar.Parser.jump ts
  return (.branch (← comparison vs test) target other,rest)

/-- Passing a restricted pointer by name forwards the borrowed cell.
Taking the address of a local or of *param has the same interpretation. -/
private def actual (vs : Vars) (a : Scalar.Actual) : Option Actual := do
  if let some i := vs.id? a.place then return ⟨i,a.pointer⟩
  guard (!a.pointer)
  let i ← vs.id? (.deref a.place)
  return ⟨i,true⟩

def block (vs : Vars) (ts : Tokens) : Option (Block × Tokens) := do
  if let some (site,rest) := Scalar.Parser.invocation ts then
    return (.call ⟨site.symbol,← site.args.mapM (actual vs),site.yes,site.no⟩,rest)
  match ts with
  | .symbol "{" :: _ => do
    let (f,rest) ← Scalar.Parser.fragment ts
    return (.fragment f,rest)
  | .name "return" :: .name "true" :: .symbol ";" :: rest => return (.ret true,rest)
  | .name "return" :: .name "false" :: .symbol ";" :: rest => return (.ret false,rest)
  | .name "if" :: .symbol "(" :: ts => branch vs ts
  | _ =>
    if let some (target,rest) := Scalar.Parser.jump ts then return (.jump target,rest)
    let (dst,rhs,next,rest) ← assign vs ts
    return (.assign dst rhs next,rest)

def parse (text : String) : Option Function := do
  let w ← Scalar.Parser.parseWorkerIn declarations block text
  guard w.helpers.isEmpty
  let vs := w.vars
  guard (decide (vs.map Variable.slot).Nodup)
  guard (decide ((w.name :: vs.map Variable.name ++ ["memcmp","vv_slice","vv_bytes"]).Nodup))
  guard (w.blocks.all (·.2.compatible vs))
  return w

end Vive.C.Mapped.Body.Parser
