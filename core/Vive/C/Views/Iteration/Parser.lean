-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Iteration.Cells
import Vive.C.Views.Preheader.Parser

/-! Read the private declarations, unsigned for test, labels,
    per-lap updates, and final destination as a single lexical
    region. The body reader retains the original statements. -/
namespace Vive.C.Views.Iteration
open Scalar (Expr Tokens)
open Scalar.Header (consume)

structure Body (α : Type) where
  init : Opening
  rows : List (String × α)
  next : String
  exit : String

private def declarations : Nat → Tokens → Option (List Memo × Tokens)
  | n+1,.name "uint64_t" :: .name id :: .symbol "=" :: ts => do
    guard (Scalar.Lexer.identifier id)
    let (e,.symbol ";" :: tail) ← Scalar.Parser.expression {} ts | none
    let (decls,last) ← declarations n tail
    return (⟨id,e,0⟩ :: decls,last)
  | _,ts => some ([],ts)

private def increments : Nat → Tokens → Option (List (String × UInt64) × Tokens)
  | n+1,.name id :: .symbol "+=" :: ts => do
    let (w,.symbol ";" :: ts) ← Ordered.constant ts | none
    let (rest,last) ← increments n ts
    return ((id,w)::rest,last)
  | _,ts => some ([],ts)

private def rows (read : Tokens → Option (α × Tokens)) : Nat → Tokens → Option (String × List (String × α) × Tokens)
  | _,.name l :: .symbol ":" :: .symbol ";" :: rest => some (l,[],rest)
  | n+1,.name l :: .symbol ":" :: tail => do
    guard (Scalar.Lexer.identifier l)
    let (b,rest) ← read tail
    let (key,rows_,rest) ← rows read n rest
    return (key,(l,b)::rows_,rest)
  | _,_ => none

def parse (read : Tokens → Option (α × Tokens)) (ts : Tokens) : Option (Body α × Tokens) := do
  let (gate,.symbol "{" :: ts) ← Preheader.Guard.parse ts | none
  let (decls,ts) ← declarations ts.length ts
  let body ← consume "for (uint64_t lap = 0; lap < laps; ++lap) {" ts
  let (head,ts) ← Scalar.Parser.jump body
  let (next,body,ts) ← rows read ts.length ts
  let (changes,.symbol "}" :: ts) ← increments ts.length ts | none
  let (exit,.symbol "}" :: .symbol "}" :: ts) ← Scalar.Parser.jump ts | none
  let .name fallback :: .symbol ":" :: _ := ts | none
  let labels := body.map Prod.fst
  guard (head ∈ labels ∧ exit ∉ labels ∧ fallback ∉ labels ∧ (next::labels).Nodup)
  let updates := changes.map Prod.fst
  guard ((names decls).Nodup ∧ updates.Nodup ∧ updates ⊆ decls.map Memo.name)
  let memos := decls.map fun m => {m with step := (changes.lookup m.name).getD 0}
  return (⟨⟨⟨gate,head,fallback⟩,memos⟩,body,next,exit⟩,ts)

end Vive.C.Views.Iteration
