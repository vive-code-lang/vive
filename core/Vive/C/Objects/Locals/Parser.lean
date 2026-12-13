-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Pieces
import Vive.C.Objects.Arrays.Syntax

namespace Vive.C.Objects.Locals
open Machine (Code)
open Scalar (Tokens Expr)

structure Member where
  base : Scalar.Place
  name : String
  home : Source
  rep : Core.IntRep
  writing : Bool
  deriving DecidableEq, Repr

def Member.place (x : Member) : Scalar.Place := .field x.base x.name

inductive Block where
  | sequence (action : Arrays.Action)
  | flagField (owner offset : Nat) (value : Bool) (next : String)
  | flag (dst : Nat) (v : Bool) (yes : String)
  | build (dst width : Nat) (pieces : List Piece) (yes : String)
  | copy (dst : Nat) (from_ : Source) (width : Nat) (numeric : Option Storage) (yes : String)
  | borrow (dst : Nat) (from_ : Source) (width : Nat) (yes : String)
  | cell (dst : Nat) (from_ : Source) (index : Expr) (length width : Nat) (yes no : String)
  | integer (field : Member) (body : Scalar.Fragment)
  deriving DecidableEq, Repr

def Block.needs : Block → Option Nat
  | .copy _ x .. | .borrow _ x .. | .cell _ x .. => if x.indirect then some x.slot else none
  | _ => none

def Block.gives (ok : Bool) : Block → Option Nat
  | .sequence (.window dst ..) | .sequence (.item dst ..) => if ok then some dst else none
  | .sequence (.exchange ..) | .sequence (.octets ..) => none
  | .copy .. | .build .. | .flag .. | .flagField .. | .integer .. => none
  | .sequence (.whole dst ..) | .borrow dst .. => some dst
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
  match ← Arrays.Parser.action c ts with
  | .item dst {source,count := some n,width,..} idx yes no => return .cell dst source idx n width yes no
  | op => return .sequence op

private def contributor (c : Code) (dst : Nat) (p : Scalar.Place) (t : String) (offset : Nat) : Option Piece := do
  let (slot,v) ← home c p
  guard (slot != dst && v.ty == t)
  return ⟨slot,offset,← measure c t,Storage.named t⟩

/-- Consume a packed product in declaration order. Array elements
    use the declared stride. Record members use their layout offsets. -/
private def product (c : Code) (ts : Tokens) : Option Block := do
  let (.field p _,_) ← exterior ts | none
  let (dst,v) ← home c p
  guard (!v.constant)
  let shape ← Declarations.lookup c.registry v.ty
  let entry (key ty : String) (suffix : Tokens) (off : Nat) (acc : List Piece × Tokens) := do
    let (.field parent name,rest) ← exterior acc.2 | none
    guard (decide (parent = p) && name == key)
    let .symbol "=" :: rhs ← rest.dropPrefix? suffix | none
    let (src,.symbol ";" :: tail) ← exterior rhs | none
    let piece ← contributor c dst src ty off
    return (piece :: acc.1,tail)
  let mut acc := ([],ts)
  match shape.form with
  | .record _ fs =>
    guard (fs.length == shape.geometry.offsets.length)
    for f in fs, offset in shape.geometry.offsets do
      acc ← entry f.name f.type_ [] offset acc
  | .array ty n =>
    let width ← measure c ty
    for i in [:n] do
      acc ← entry "data" ty [.symbol "[",.number i,.symbol "]"] (i*width) acc
  return .build dst shape.geometry.size acc.1.reverse (← jump acc.2)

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

private def fieldRead? : Expr → Option Scalar.Place
  | .load (.outer p@(.field ..)) => some p
  | .cast _ x | .unary _ x | .wordCount _ x => fieldRead? x
  | .binary _ a b | .wordExtreme _ a b | .wordLanes _ _ a b => fieldRead? a <|> fieldRead? b
  | .wordSelect t a b | .cond t a b => fieldRead? t <|> fieldRead? a <|> fieldRead? b
  | _ => none

/-- Interpret one named integer member as a scalar cell. A checked
    conversion can read the member through a private temporary. -/
private def numeric (c : Code) (dst : Option Scalar.Place) (rhs : Expr) (body : List Scalar.Action) : Option Member := do
  let (place,writing) ← match dst,rhs with
    | some p@(.field ..),_ => some (p,true)
    | _,.load (.temp i) => body.findSome? fun
        | .assign (.temp j) x => if i == j then (fieldRead? x).map (·,false) else none
        | _ => none
    | _,_ => (fieldRead? rhs).map (·,false)
  let .field base key := place | none
  let x ← source c place
  let parent ← c.worker.vars[x.slot]?
  guard (!x.indirect && !(writing && parent.constant))
  let some (.integer r) := Storage.named x.ty | none
  return ⟨base,key,x,r,writing⟩

def integer? (c : Code) : Machine.Block → Option Block
  | .assign dst rhs y => do
    let x ← numeric c (some dst) rhs []
    return .integer x ⟨[],[.assign (.outer dst) rhs],y⟩
  | .branch test y n => do
    let x ← numeric c none test []
    return .integer x ⟨[],[.branch test y],n⟩
  | .fragment f => do
    let some (.assign (.outer dst) rhs) := f.body.getLast? | none
    return .integer (← numeric c (some dst) rhs f.body) f
  | _ => none

def parse (c : Code) (ts : Tokens) :=
  indexed c ts <|> assign c ts <|> flag c ts <|> product c ts <|> fill c ts

end Parser

end Vive.C.Objects.Locals
