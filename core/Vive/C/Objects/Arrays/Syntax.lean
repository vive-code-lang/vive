-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Locals.Place

namespace Vive.C.Objects.Arrays
open Machine (Code)
open Scalar (Place Expr Tokens)
open Locals (Source)

/-- A fixed array supplies its declared extent. A slice supplies
    the pointer and count stored in the same C descriptor. -/
structure Elements where
  source : Source
  count : Option Nat
  width : Nat
  element : String
  deriving DecidableEq, Repr

inductive Action where
  | window (dst : Nat) (e : Elements) (first len : Expr) (yes no : String)
  | item (dst : Nat) (e : Elements) (idx : Expr) (yes no : String)
  | exchange (e : Elements) (idx : Expr) (value : Nat) (yes no : String)
  | octets (dst : Place) (e : Elements) (idx : Expr) (layout : Core.ByteLayout) (yes no : String)
  | whole (dst : Nat) (e : Elements) (yes : String)
  deriving DecidableEq, Repr

namespace Parser
open Objects.Parser (operand exterior)

private def jump (ts : Tokens) : Option String := do
  let (label,[]) ← Scalar.Parser.jump ts | none
  return label

private def limit : Tokens → Option (Sum Nat Place × Tokens)
  | .number n :: tail => some (.inl n,tail)
  | ts => (Objects.Parser.field "len" ts).map fun (p,rest) => (.inr p,rest)

private def elements (c : Code) (buffer : Place) (length : Sum Nat Place) (ty : String) : Option Elements := do
  let base ← Locals.source c buffer
  let width ← Locals.measure c ty
  match length with
  | .inl limit_ =>
    let decl ← Declarations.lookup c.registry base.ty
    let .array elem n := decl.form | none
    guard (ty == elem && limit_ == n)
    return ⟨base,some n,width,ty⟩
  | .inr ptr =>
    guard (decide (ptr = buffer) && base.ty == "vv_slice" && base.offset == 0 && !base.indirect)
    return ⟨base,none,width,ty⟩

def window (c : Code) (ts : Tokens) : Option Action := do
  let .name "if" :: .symbol "(" :: .name "vv_slice_open" :: .symbol "(" :: .symbol "&" :: ts := ts | none
  let (dst,.symbol "," :: ts) ← exterior ts | none
  let (base,.symbol "," :: ts) ← Objects.Parser.field "data" ts | none
  let (cap,.symbol "," :: ts) ← limit ts | none
  let (off,.symbol "," :: ts) ← operand ts | none
  let (len,.symbol "," :: .name "sizeof" :: .symbol "(" :: .name ty :: .symbol ")" ::
      .symbol ")" :: .symbol ")" :: ts) ← operand ts | none
  let (yes,ts) ← Scalar.Parser.jump ts
  return .window (← Locals.put c dst "vv_slice" false) (← elements c base cap ty) off len yes (← jump ts)

private def whole (c : Code) (ts : Tokens) : Option Action := do
  let .whole dst base (.fixed n) yes ← Objects.Parser.whole ts | none
  let src ← Locals.source c base
  let .array ty _ := (← Declarations.lookup c.registry src.ty).form | none
  return .whole (← Locals.put c dst "vv_slice" false) (← elements c base (.inl n) ty) yes

private structure IndexGuard where
  index : Expr
  limit : Sum Nat Place
  no : String

private def refusal (ts : Tokens) : Option (IndexGuard × Tokens) := do
  let .name "if" :: .symbol "(" :: .symbol "!" :: .symbol "(" :: ts := ts | none
  let (idx,.symbol "<" :: ts) ← operand ts | none
  let (n,.symbol ")" :: .symbol ")" :: ts) ← limit ts | none
  let (no,ts) ← Scalar.Parser.jump ts
  return (⟨idx,n,no⟩,ts)

private structure At where
  ty : String
  source : Place
  index : Expr
  deriving DecidableEq

private def element (readOnly : Bool) (ts : Tokens) : Option (At × Tokens) := do
  let .symbol "(" :: .symbol "(" :: ts := ts | none
  let ts ← if readOnly then
      match ts with | .name "const" :: rest => some rest | _ => none
    else some ts
  let .name ty :: .symbol "*" :: .symbol ")" :: ts := ts | none
  let (source,.symbol ")" :: .symbol "[" :: ts) ← Objects.Parser.field "data" ts | none
  let (idx,.symbol "]" :: ts) ← operand ts | none
  return (⟨ty,source,idx⟩,ts)

/-- Both sides of the exchange designate the same typed element.
    The old value travels through a fresh, block-local temporary. -/
private def IndexGuard.exchange (g : IndexGuard) (c : Code) (ty tmp : String) (ts : Tokens) : Option Action := do
  let (src,.symbol ";" :: ts) ← element false ts | none
  let (dst,.symbol "=" :: ts) ← element false ts | none
  let (value,.symbol ";" :: ts) ← exterior ts | none
  let (target,.symbol "=" :: .name old :: .symbol ";" :: .symbol "}" :: ts) ← exterior ts | none
  guard (Scalar.Lexer.identifier tmp && !c.worker.vars.any (·.name == tmp) && old == tmp && tmp != ty)
  guard (decide (src = dst ∧ src.index = g.index ∧ value = target) && src.ty == ty)
  let seq ← elements c src.source g.limit ty
  let home ← c.worker.vars[seq.source.slot]?
  guard (!home.constant && !seq.source.indirect && seq.count.isSome && seq.source.offset == 0)
  return .exchange seq g.index (← Locals.put c value ty false) (← jump ts) g.no

private def IndexGuard.item (g : IndexGuard) (c : Code) (ts : Tokens) : Option Action := do
  let (dst,.symbol "=" :: .symbol "&" :: ts) ← exterior ts | none
  let (src,.symbol ";" :: ts) ← element true ts | none
  guard (decide (src.index = g.index))
  let seq ← elements c src.source g.limit src.ty
  return .item (← Locals.put c dst src.ty true) seq g.index (← jump ts) g.no

def indexed (c : Code) (ts : Tokens) : Option Action := do
  let (g,ts) ← refusal ts
  match ts with
  | .symbol "{" :: .name ty :: .name tmp :: .symbol "=" :: ts => g.exchange c ty tmp ts
  | ts => g.item c ts

/-- A checked packed load through the octet pointer of a slice. Both
    preprocessor arms and the length test must name that descriptor. -/
private def octets (c : Code) (ts : Tokens) : Option Action := do
  let (t,[]) ← Views.Packed.parseFrom true ts | none
  let .load dst := t.action | none
  let some (test,no) := t.refusal | none
  let len := Expr.load (.outer (.field t.view "len"))
  let short := if t.layout == .u8 then Expr.binary .ge (.load (.temp 0)) len
    else Views.Packed.outside len t.layout.bytes
  guard (t.displacement == 0 && t.shift == 0 && test == short)
  let seq ← elements c t.view (.inr t.view) "uint8_t"
  return .octets dst seq t.index t.layout t.success no

def action (c : Code) (ts : Tokens) := indexed c ts <|> window c ts <|> octets c ts <|> whole c ts
end Parser

end Vive.C.Objects.Arrays
