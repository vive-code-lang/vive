-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Calls
import Vive.C.Views.Worker.Variables

/-! Parse mixed worker arguments, including temporary descriptor
    literals. The range literal must use the same count in its
    conditional and length field, and the same parent on both
    branches. A separate optional guard precedes the invocation. -/
namespace Vive.C.Views.Call
open Scalar (Expr Place Tokens)

structure Window where
  parent : Place
  start : Expr
  count : Expr
  stride : Nat
  deriving DecidableEq, Repr

/-- A local descriptor assignment. A cut carries its byte offset and count. -/
structure ByteWindow where
  dst : Place
  edit : Bool
  parent : Place
  bounds? : Option (Expr × Expr)
  deriving DecidableEq, Repr

def Window.bounds (size a b : Expr) : List Expr :=
  [.binary .gt a size,.binary .gt b (.binary .sub size a)]

def Window.tests (w : Window) : List Expr :=
  let size := Expr.load (.outer (.field w.parent "len"))
  if w.stride == 1 then Window.bounds size w.count w.start else Window.bounds size w.start w.count

inductive Operand where
  | actual (var : Scalar.Actual)
  | copy (ty : Scalar.CType) (place : Place)
  | borrow (pointer : Bool) (place : Place)
  | child (pointer edit : Bool) (window : Window)
  deriving DecidableEq, Repr

structure Site extends Scalar.Invocation Operand where
  preflight : Option (Expr × String)
  deriving DecidableEq, Repr

def terms : Expr → List Expr
  | .orElse x y => terms x ++ terms y
  | x => [x]

def Site.tests (s : Site) := s.preflight.elim [] (terms ∘ Prod.fst)
def Site.refusal (s : Site) := s.preflight.elim s.no Prod.snd

namespace Parser

private def primary (ts : Tokens) := Scalar.Parser.operand {} ts

private def readOnly (ts : Tokens) : Option (Place × Tokens) := do
  let (.load (.outer (.field parent "data")), .symbol "," :: ts) ← primary ts | none
  let (.load (.outer (.field same "len")), .symbol "}" :: ts) ← primary ts | none
  guard (same == parent)
  return (parent,ts)

private def size (ts : Tokens) : Option (Expr × Tokens) := do
  let .symbol "(" :: .name "size_t" :: .symbol ")" :: ts := ts | none
  primary ts

private def window (ts : Tokens) : Option (Window × Tokens) := do
  let .symbol "(" :: ts := ts | none
  let (n, .symbol "?" :: ts) ← primary ts | none
  let (.load (.outer (.field p "data")), .symbol "+" :: ts) ← primary ts | none
  let (offset,ts) ← size ts
  let (stride,ts) ← match ts with
    | .symbol ":" :: rest => some (1,rest)
    | .symbol "*" :: .number width :: .symbol ":" :: rest => some (width,rest)
    | _ => none
  let (.load (.outer (.field original "data")), .symbol ")" :: .symbol "," :: ts) ← primary ts | none
  let (len, .symbol "}" :: ts) ← size ts | none
  guard (original == p && len == n)
  return (⟨p,offset,n,stride⟩,ts)

private def literal (pointer : Bool) (ts : Tokens) : Option (Operand × Tokens) := do
  let .name "VV_LITERAL" :: .symbol "(" :: .name ty :: .symbol ")" :: .symbol "{" :: ts := ts | none
  match ty with
  | "vv_bytes" =>
    if let some (place,tail) := readOnly ts then return (.borrow pointer place,tail)
    let (w,tail) ← window ts
    return (.child pointer false w,tail)
  | "vv_mutbytes" =>
    let (w,tail) ← window ts
    return (.child pointer true w,tail)
  | _ => none

def operand : Tokens → Option (Operand × Tokens)
  | full@(.name "vv_arg_address" :: .symbol "(" :: ts) => do
    if let some (ty,p,tail) := Scalar.Parser.wordTemporary full then return (.copy ty p,tail)
    let (value, .symbol ")" :: rest) ← literal true ts | none
    return (value,rest)
  | ts => literal false ts <|> (Scalar.Parser.actual ts).map fun (var,tail) => (.actual var,tail)

/-- The guarded assignment uses the same parent, count and offset
    in its bounds tests and its descriptor literal. -/
def byteWindow (ts : Tokens) : Option (ByteWindow × String × String × Tokens) := do
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (.unary .logicalNot (.unary .logicalNot outside), .symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (refused,ts) ← Scalar.Parser.jump ts
  let (.outer dst,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (.child false edit child,.symbol ";" :: ts) ← operand ts | none
  let checks := terms outside
  guard (child.stride == 1 && (checks == child.tests ||
    checks == Window.bounds (.load (.outer (.field child.parent "len"))) child.start child.count))
  let (accepted,ts) ← Scalar.Parser.jump ts
  return (⟨dst,edit,child.parent,some (child.start,child.count)⟩,accepted,refused,ts)

def call (ts : Tokens) : Option (Site × Tokens) := do
  if let some (site,rest) := Scalar.Parser.invocationWith operand ts then return (⟨site,none⟩,rest)
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (test, .symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (label,ts) ← Scalar.Parser.jump ts
  let (site,rest) ← Scalar.Parser.invocationWith operand ts
  return (⟨site,some (test,label)⟩,rest)

end Parser
end Vive.C.Views.Call
