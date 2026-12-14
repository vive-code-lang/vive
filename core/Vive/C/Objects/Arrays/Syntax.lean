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

open Read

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

def window (c : Code) : Tokens → Option Action := complete do
  let dst ← after "if (vv_slice_open(&" exterior
  let base ← after "," (Objects.Parser.field "data")
  let cap ← after "," limit
  let off ← after "," operand
  let len ← after "," operand
  let ty ← after ", sizeof(" named
  let yes ← target ")))"
  let some dst := Locals.put c dst "vv_slice" false | failure
  let some seq := elements c base cap ty | failure
  return .window dst seq off len yes (← Scalar.Parser.jump)

private def whole (c : Code) (ts : Tokens) : Option Action := do
  let .whole dst base (.fixed n) yes ← Objects.Parser.whole ts | none
  let src ← Locals.source c base
  let .array ty _ := (← Declarations.lookup c.registry src.ty).form | none
  return .whole (← Locals.put c dst "vv_slice" false) (← elements c base (.inl n) ty) yes

private structure IndexGuard where
  index : Expr
  limit : Sum Nat Place
  no : String

private def refusal : Read IndexGuard := do
  let idx ← after "if (!(" operand
  return ⟨idx,← after "<" limit,← target "))"⟩

private structure At where
  ty : String
  source : Place
  index : Expr
  deriving DecidableEq

private def element (readOnly : Bool) : Read At := do
  skip "(("
  if readOnly then skip "const"
  let ty ← named
  let source ← after "*)" (Objects.Parser.field "data")
  let idx ← after ")[" operand
  skip "]"
  return ⟨ty,source,idx⟩

/-- Both sides of the exchange designate the same typed element.
    The old value travels through a fresh, block-local temporary. -/
private def IndexGuard.exchange (g : IndexGuard) (c : Code) (ty tmp : String) : Read Action := do
  let src ← element false
  let dst ← after ";" (element false)
  let value ← after "=" exterior
  let target ← after ";" exterior
  let old ← after "=" named
  skip "; }"
  guard (Scalar.Lexer.identifier tmp && !c.worker.vars.any (·.name == tmp) && old == tmp && tmp != ty)
  guard (decide (src = dst ∧ src.index = g.index ∧ value = target) && src.ty == ty)
  let some seq := elements c src.source g.limit ty | failure
  let some home := c.worker.vars[seq.source.slot]? | failure
  guard (!home.constant && !seq.source.indirect && seq.count.isSome && seq.source.offset == 0)
  let some slot := Locals.put c value ty false | failure
  return .exchange seq g.index slot (← Scalar.Parser.jump) g.no

private def IndexGuard.item (g : IndexGuard) (c : Code) : Read Action := do
  let dst ← exterior
  let src ← after "= &" (element true)
  skip ";"
  guard (decide (src.index = g.index))
  let some seq := elements c src.source g.limit src.ty | failure
  let some dst := Locals.put c dst src.ty true | failure
  return .item dst seq g.index (← Scalar.Parser.jump) g.no

def indexed (c : Code) : Tokens → Option Action := complete do
  let g ← refusal
  if ← accept "{" then
    let ty ← named
    let tmp ← named
    after "=" (g.exchange c ty tmp)
  else g.item c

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

def action (c : Code) (ts : Tokens) :=
  match ts with
  | .name "if" :: _ => indexed c ts <|> window c ts
  | .symbol "{" :: _ => octets c ts
  | _ => whole c ts
end Parser

end Vive.C.Objects.Arrays
