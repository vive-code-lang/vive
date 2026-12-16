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
  | item (dst : Nat) (e : Elements) (idx : Expr) (yes : String) (no : Option String)
  | exchange (e : Elements) (idx : Expr) (value : Nat) (yes no : String)
  | octets (dst : Place) (e : Elements) (idx : Expr) (layout : Core.ByteLayout) (yes no : String)
  | whole (dst : Nat) (e : Elements) (yes : String)
  deriving DecidableEq, Repr

def Action.unchecked : Action → Bool
  | .item _ _ _ _ none => true
  | _ => false

namespace Parser
open Objects.Parser (operand exterior)

open Read

private def limit : Tokens → Option (Sum Nat Place × Tokens)
  | .number n :: tail => some (.inl n,tail)
  | ts => (Objects.Parser.field "len" ts).map fun (p,rest) => (.inr p,rest)

private def elements (c : Code) (buffer : Place) (length : Option (Sum Nat Place)) (ty : String) : Option Elements := do
  let base ← Locals.source c buffer
  let width ← Locals.measure c ty
  if base.ty == "vv_slice" then
    guard (base.offset == 0 && !base.indirect && length.all (fun n => decide (n = .inr buffer)))
    return ⟨base,none,width,ty⟩
  let .array elem n := (← Declarations.lookup c.registry base.ty).form | none
  guard (ty == elem && length.all (fun l => decide (l = .inl n)))
  return ⟨base,some n,width,ty⟩

def window (c : Code) : Tokens → Option Action := complete do
  let dst ← after "if (vv_slice_open(&" exterior
  let base ← after "," (Objects.Parser.field "data")
  let cap ← after "," limit
  let off ← after "," operand
  let len ← after "," operand
  let ty ← after ", sizeof(" named
  let yes ← target ")))"
  let some dst := Locals.put c dst "vv_slice" false | failure
  let some seq := elements c base (some cap) ty | failure
  return .window dst seq off len yes (← Scalar.Parser.jump)

private def whole (c : Code) (ts : Tokens) : Option Action := do
  let .whole dst base (.fixed n) yes ← Objects.Parser.whole ts | none
  let src ← Locals.source c base
  let .array ty _ := (← Declarations.lookup c.registry src.ty).form | none
  return .whole (← Locals.put c dst "vv_slice" false) (← elements c base (some (.inl n)) ty) yes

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

private def element (c : Code) : Read At := do
  let (ty,source) ← if ← accept "((const" then do
    let ty ← named
    let source ← after "*)" (Objects.Parser.field "data")
    guard ((Locals.source c source).any (·.ty == "vv_slice"))
    skip ")"
    pure (ty,source)
  else do
    let source ← Objects.Parser.field "data"
    let some base := Locals.source c source | failure
    let some decl := Declarations.lookup c.registry base.ty | failure
    let .array ty _ := decl.form | failure
    pure (ty,source)
  let idx ← after "[" operand
  skip "]"
  return ⟨ty,source,idx⟩

/-- Both sides of the exchange designate the same typed element.
    The old value travels through a fresh, block-local temporary. -/
private def IndexGuard.exchange (g : IndexGuard) (c : Code) (ty tmp : String) : Read Action := do
  let src ← element c
  let dst ← after ";" (element c)
  let value ← after "=" exterior
  let target ← after ";" exterior
  let old ← after "=" named
  skip "; }"
  guard (Scalar.Lexer.identifier tmp && !c.worker.vars.any (·.name == tmp) && old == tmp && tmp != ty)
  guard (decide (src = dst ∧ src.index = g.index ∧ value = target) && src.ty == ty)
  let some seq := elements c src.source (some g.limit) ty | failure
  let some home := c.worker.vars[seq.source.slot]? | failure
  guard (!home.constant && !seq.source.indirect && seq.count.isSome && seq.source.offset == 0)
  let some slot := Locals.put c value ty false | failure
  return .exchange seq g.index slot (← Scalar.Parser.jump) g.no

private def item (c : Code) (dst : Place) (g : Option IndexGuard) : Read (Nat × Elements × Expr × String) := do
  let src ← element c
  skip ";"
  guard (g.all fun t => decide (src.index = t.index))
  let some seq := elements c src.source (g.map IndexGuard.limit) src.ty | failure
  let some dst := Locals.put c dst src.ty true | failure
  return (dst,seq,src.index,← Scalar.Parser.jump)

def uncheckedItem (c : Code) (dst : Place) := item c dst none

def indexed (c : Code) : Tokens → Option Action := complete do
  let g ← refusal
  if ← accept "{" then
    let ty ← named
    let tmp ← named
    after "=" (g.exchange c ty tmp)
  else
    let dst ← exterior
    let (dst,seq,idx,yes) ← after "= &" (item c dst (some g))
    return .item dst seq idx yes (some g.no)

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
  let seq ← elements c t.view (some (.inr t.view)) "uint8_t"
  return .octets dst seq t.index t.layout t.success no

def action (c : Code) (ts : Tokens) :=
  match ts with
  | .name "if" :: _ => indexed c ts <|> window c ts
  | .symbol "{" :: _ => octets c ts
  | _ => whole c ts
end Parser

end Vive.C.Objects.Arrays
