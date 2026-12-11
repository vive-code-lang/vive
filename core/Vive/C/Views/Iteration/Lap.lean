-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Ordered
import Vive.C.Scalar.Header.Tokens
import Vive.C.Scalar.TokenReader

/-! Both counted-loop readers follow the same C labels and per-lap
    updates. Each supplies its statement reader and binds its own locals. -/
namespace Vive.C.Views.Iteration
open Scalar (Expr Tokens TokenReader)

structure Lap (α : Type) where
  head : String
  rows : List (String × α)
  next : String
  changes : List (String × UInt64)
  exit : String
  fallback : String

def declaration : TokenReader (String × Expr) := fun ts => do
  let .name "uint64_t" :: .name id :: .symbol "=" :: ts := ts | none
  guard (Scalar.Lexer.identifier id && id != "lap" && id != "laps")
  let (e,.symbol ";" :: rest) ← Scalar.Parser.expression {} ts | none
  return ((id,e),rest)

private def increment : TokenReader (String × UInt64) := fun ts => do
  let .name id :: .symbol "+=" :: ts := ts | none
  let (w,.symbol ";" :: rest) ← Ordered.constant ts | none
  return ((id,w),rest)

private def row (read : TokenReader α) : TokenReader (String × α) := fun ts => do
  let .name l :: .symbol ":" :: tail := ts | none
  guard (!(tail matches .symbol ";" :: _) && Scalar.Lexer.identifier l)
  let (b,rest) ← read tail
  return ((l,b),rest)

/-- The empty labeled statement ends one lap. The next label after
    the scoped loop stays in the token stream as its fallback. -/
def Lap.parse (read : TokenReader α) : TokenReader (Lap α) := fun ts => do
  let ts ← inline <| Scalar.Header.consume "for (uint64_t lap = 0; lap < laps; ++lap) {" ts
  let (head,ts) ← Scalar.Parser.jump ts
  let (rows,.name next :: .symbol ":" :: .symbol ";" :: ts) := TokenReader.many (row read) ts | none
  let (changes,.symbol "}" :: ts) := TokenReader.many increment ts | none
  let (exit,.symbol "}" :: .symbol "}" :: ts) ← Scalar.Parser.jump ts | none
  let .name fallback :: .symbol ":" :: _ := ts | none
  return (⟨head,rows,next,changes,exit,fallback⟩,ts)

end Vive.C.Views.Iteration
