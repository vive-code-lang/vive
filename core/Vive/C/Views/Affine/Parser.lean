-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Test

/-! Packed and ordinary byte instructions have the same grammar
    as their labeled counterparts. Each generated local jump
    reaches the marker immediately following it. -/
namespace Vive.C.Views.Affine.Parser
open Scalar (Place Expr Tokens)
open Scalar.Header (consume)

private def word (ts : Tokens) : Option (Place × Expr × Tokens) := do
  let (.outer p,.symbol "=" :: rest) ← Scalar.Parser.object {} ts | none
  let (e,.symbol ";" :: tail) ← Scalar.Parser.expression {} rest | none
  return (p,e,tail)

def marker (name : String) (ts : Tokens) : Option Tokens := do
  guard (name.startsWith "aff_next_")
  consume (name ++ ":;") ts

def action (ts : Tokens) : Option (Action × Tokens) := do
  if let some (t,rest) := Packed.parse ts then return (.packed t,← marker t.success rest)
  if let some (t,rest) := Transfer.parse ts then
    let (before,_) ← Transfer.preamble ts
    return (.byte (before.map Prod.fst) t,← marker t.success rest)
  if let some (s,rest) := Call.Parser.call ts then return (.call s,← marker s.yes rest)
  let (p,e,rest) ← word ts
  let tail ← match Scalar.Parser.jump rest with
    | none => some rest
    | some (sym,end_) => marker sym end_
  return (.assign p e,tail)

def actions : Nat → Tokens → Option (List Action × Tokens)
  | 0,_ => none
  | _+1,.symbol "}"::rest => some ([],rest)
  | n+1,ts => do
    if let some (name,tail) := Scalar.Parser.jump ts then
      return ← actions n (← marker name tail)
    let (op,rest) ← action ts
    let (tail,end_) ← actions n rest
    return (op::tail,end_)

def test (ts : Tokens) : Option (Guard × Tokens) := do
  let rest ← consume "{ const uint64_t aff_rows = UINT64_C(1), aff_columns =" ts
  let (n,rest) ← Scalar.Parser.expression {} rest
  let count ← limit n
  let (cond_,rest) ← Scalar.Parser.expression {} (← consume "; if (" rest)
  return (← tests count cond_,← consume ") {" rest)

def first (cursor : Place) (ts : Tokens) : Option Tokens := do
  let rest ← consume "for (uint64_t aff_column = 0; aff_column < aff_columns; ++aff_column) {" ts
  let (slot,val,tail) ← word rest
  guard (slot = cursor ∧ val = Counted.operand (.name "aff_column"))
  return tail

private def finish (cursor : Place) (ts : Tokens) : Option (String × String × Tokens) := do
  let (slot,val,tail) ← word ts
  guard (slot = cursor ∧ val = Counted.operand (.name "aff_columns"))
  let (exit,rest) ← Scalar.Parser.jump tail
  let tail ← consume "} }" rest
  let .name fallback :: .symbol ":" :: _ := tail | none
  return (exit,fallback,tail)

def parse (ts : Tokens) : Option (Loop × Tokens) := do
  let (g,rest) ← test ts
  let ts ← first g.cursor rest
  let (body,tail) ← actions ts.length ts
  let (exit,fallback,rest) ← finish g.cursor tail
  return (⟨g,body,exit,fallback⟩,rest)

end Vive.C.Views.Affine.Parser
