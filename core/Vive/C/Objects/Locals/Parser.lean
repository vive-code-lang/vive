-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Pieces

namespace Vive.C.Objects.Locals
open Machine (Code)
open Scalar (Tokens Expr)

inductive Block where
  | flagField (owner offset : Nat) (value : Bool) (next : String)
  | flag (dst : Nat) (v : Bool) (yes : String)
  | build (dst width : Nat) (pieces : List Piece) (yes : String)
  | copy (dst : Nat) (from_ : Source) (width : Nat) (numeric : Option Storage) (yes : String)
  | borrow (dst : Nat) (from_ : Source) (width : Nat) (yes : String)
  | cell (dst : Nat) (from_ : Source) (index : Expr) (length width : Nat) (yes no : String)
  deriving DecidableEq, Repr

def Block.needs : Block → Option Nat
  | .copy _ x .. | .borrow _ x .. | .cell _ x .. => if x.indirect then some x.slot else none
  | _ => none

def Block.gives (ok : Bool) : Block → Option Nat
  | .copy .. | .build .. | .flag .. | .flagField .. => none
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

private def contributor (c : Code) (dst : Nat) (p : Scalar.Place) (t : String) (offset : Nat) : Option Piece := do
  let (slot,v) ← home c p
  guard (slot != dst && v.ty == t)
  return ⟨slot,offset,← measure c t,Storage.named t⟩

private def entries (c : Code) (dst : Nat) (p : Scalar.Place) (i : Nat) :
    List (Declarations.Field × Nat) → Tokens → Option (List Piece × Tokens)
  | [],ts => some ([],ts)
  | (f,off)::fs,ts => do
    let (.field parent name,.symbol "=" :: ts) ← exterior ts | none
    guard (decide (parent = p) && (name == "f" ++ toString i || name == f.alias))
    let (src,.symbol ";" :: ts) ← exterior ts | none
    let piece ← contributor c dst src f.type_ off
    let (more,ts) ← entries c dst p (i+1) fs ts
    return (piece::more,ts)

private def record (c : Code) (ts : Tokens) : Option Block := do
  let (.field p _,_) ← exterior ts | none
  let (dst,v) ← home c p
  guard (!v.constant)
  let shape ← Declarations.lookup c.registry v.ty
  let .record _ fs := shape.form | none
  guard (fs.length == shape.geometry.offsets.length)
  let (pieces,rest) ← entries c dst p 0 (fs.zip shape.geometry.offsets) ts
  return .build dst shape.geometry.size pieces (← jump rest)

private def fill (c : Code) (ts : Tokens) : Option Block := do
  let .name "for" :: _ := ts | none
  let .fill dst src count label ← Objects.Parser.fragment ts | none
  let (i,v) ← home c dst
  let decl ← Declarations.lookup c.registry v.ty
  let .array ty n := decl.form | none
  guard (!v.constant && n == count)
  let part ← contributor c i src ty 0
  return .build i decl.geometry.size ((List.range n).map fun k => {part with offset := k * part.width}) label

private def flag (c : Code) (ts : Tokens) : Option Block := do
  let (dst,.symbol "=" :: .name b :: .symbol ";" :: rest) ← exterior ts | none
  guard (b == "true" || b == "false")
  if let .field .. := dst then
    let x ← source c dst
    let parent ← c.worker.vars[x.slot]?
    guard (!x.indirect && !parent.constant && x.ty == "bool")
    return .flagField x.slot x.offset (b == "true") (← jump rest)
  let (i,v) ← home c dst
  guard (!v.constant && v.ty == "bool")
  return .flag i (b == "true") (← jump rest)

def parse (c : Code) (ts : Tokens) :=
  indexed c ts <|> assign c ts <|> flag c ts <|> record c ts <|> fill c ts

end Parser

end Vive.C.Objects.Locals
