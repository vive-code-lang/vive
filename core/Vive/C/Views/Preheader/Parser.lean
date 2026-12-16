-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Preheader.Model
import Vive.C.Scalar.Header.Tokens

/-! Read arbitrary ordered conjunctions around a runtime count. A
    window supplies the actual lap count, extent and affine byte
    offsets, with constant signs and unsigned coefficients. -/
namespace Vive.C.Views.Preheader

open Scalar (Expr Tokens)
open Scalar.Header (consume)

private def term (ts : Tokens) : Option Expr := do
  let (e,[]) ← Scalar.Parser.expression {} ts | none
  return e

private def coefficient (ts : Tokens) : Option (Bool × UInt64 × Tokens) := do
  let .symbol "," :: .name negative :: .symbol "," :: ts := ts | none
  guard (negative == "true" || negative == "false")
  let (n,tail) ← Ordered.constant ts
  return (negative == "true",n,tail)

def Span.parse (ts : Tokens) : Option Span := do
  let ts ← consume "vv_rt_loop_span(laps," ts
  let (length_,.symbol "," :: .number width :: .symbol "," :: ts) ← Scalar.Parser.expression {} ts | none
  guard (width < UInt64.size)
  let (base,ts) ← Scalar.Parser.expression {} ts
  let (subtractBase,scale,ts) ← coefficient ts
  let (subtractOffset,offset,ts) ← coefficient ts
  let (down,step,[.symbol ")"]) ← coefficient ts | none
  return ⟨length_,width.toUInt64,base,subtractBase,scale,subtractOffset,offset,down,step⟩

private def after : Tokens → Option Clause
  | ts@(.name "vv_rt_loop_span" :: _) => (Span.parse ts).map .window
  | ts => (term ts).map .scalar

private def terms (before : List Expr) : List Tokens → Option Guard
  | [] => none
  | ts::tail => do
    if let some n := Scalar.Ordered.Count.parse {} "laps" ts then return ⟨before.reverse,n,← tail.mapM after⟩
    terms ((← term ts) :: before) tail

def Guard.expression (ts : Tokens) : Option (Guard × Tokens) := do
  let (parts,ts) ← Scalar.Ordered.Guard.parts ts
  return (← terms [] parts,ts)

def Guard.parse (ts : Tokens) : Option (Guard × Tokens) := do
  Guard.expression (← Scalar.Ordered.preamble ts)

/-- Literal trip tests finish with the ordinary comparison. The
    body checker still validates every arm against the source test. -/
private def original : Expr → Expr
  | .cond _ _ rest => original rest
  | test_ => test_

def Dispatch.parse (ts : Tokens) : Option (Dispatch × Tokens) := do
  if let .symbol "{" :: .name "if" :: .symbol "(" :: ts := ts then
    let (parts,body) ← Scalar.Ordered.Guard.parts ts
    let (edges,body) ← Ordered.destinations body
    let .name label :: .symbol ":" :: .name "if" :: .symbol "(" :: expr := body | none
    guard (label == edges.yes)
    let (test_,.symbol ")" :: _) ← Scalar.Parser.expression {} expr | none
    let .binary .lt lo hi := original test_ | none
    return (Dispatch.direct (← parts.mapM term) hi lo edges,body)
  let (g,ts) ← Guard.parse ts
  let (edges,ts) ← Ordered.destinations ts
  return (⟨g,edges.yes,edges.no⟩,ts)

end Vive.C.Views.Preheader
