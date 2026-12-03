-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Place

namespace Vive.C.Objects.Locals
open Machine (Code)
open Scalar (Tokens Expr)

inductive Block where
  | copy (dst : Nat) (from_ : Source) (width : Nat) (numeric : Option Storage) (yes : String)
  | borrow (dst : Nat) (from_ : Source) (width : Nat) (yes : String)
  | cell (dst : Nat) (from_ : Source) (index : Expr) (length width : Nat) (yes no : String)
  deriving DecidableEq, Repr

def Block.needs (b : Block) :=
  let x := match b with | .copy _ s .. | .borrow _ s .. | .cell _ s .. => s
  if x.indirect then some x.slot else none

def Block.gives (ok : Bool) : Block → Option Nat
  | .copy .. => none
  | .borrow dst .. => some dst
  | .cell dst .. => if ok then some dst else none

namespace Parser
open Objects.Parser (exterior operand)

private def jump (ts : Tokens) : Option String := do
  let (label,[]) ← Scalar.Parser.jump ts | none
  return label

private def assign (c : Code) (ts : Tokens) : Option Block := do
  let (dst,.symbol "=" :: tail) ← exterior ts | none
  let (loan,tail) := match tail with | .symbol "&" :: t => (true,t) | _ => (false,tail)
  let (src,.symbol ";" :: ts) ← exterior tail | none
  let loc ← source c src
  let numeric := Storage.named loc.ty
  guard (loan || loc.indirect || numeric.isNone || (src matches .field ..))
  let width ← measure c loc.ty
  let dst ← put c dst loc.ty loan
  let yes ← jump ts
  if loan then return .borrow dst loc width yes
  return .copy dst loc width numeric yes

private def indexed (c : Code) (ts : Tokens) : Option Block := do
  let .name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: ts := ts | none
  let (idx,.symbol "<" :: .number limit :: .symbol ")" :: .symbol ")" :: ts) ← operand ts | none
  let (no,ts) ← Scalar.Parser.jump ts
  let (dst,.symbol "=" :: .symbol "&" :: .symbol "(" :: .symbol "(" :: .name "const" ::
      .name ty :: .symbol "*" :: .symbol ")" :: ts) ← exterior ts | none
  let (base,.symbol ")" :: .symbol "[" :: ts) ← Objects.Parser.field "data" ts | none
  let (actual,.symbol "]" :: .symbol ";" :: ts) ← operand ts | none
  let from_ ← source c base
  let decl ← Declarations.lookup c.registry from_.ty
  let .array elem n := decl.form | none
  guard (ty == elem && limit == n && decide (actual = idx))
  return .cell (← put c dst ty true) from_ idx n (← measure c ty) (← jump ts) no

def parse (c : Code) (ts : Tokens) := indexed c ts <|> assign c ts

end Parser

end Vive.C.Objects.Locals
