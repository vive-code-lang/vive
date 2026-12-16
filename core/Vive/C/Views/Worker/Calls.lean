-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Calls
import Vive.C.Views.Worker.Variables
import Vive.C.Reader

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

structure Series where
  pitch : Expr
  rows : Expr
  index : Expr
  deriving DecidableEq, Repr

structure Cut where
  origin : Expr
  count : Expr
  series? : Option Series
  deriving DecidableEq, Repr

/-- Copy a descriptor or select a guarded byte window. -/
structure ByteWindow where
  dst : Place
  edit : Bool
  parent : Place
  bounds? : Option Cut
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

private def primary : Read Expr := Scalar.Parser.operand {}

private def readOnly : Read Place := do
  let .field p "data" ← Read.load | failure
  Read.equal (Read.after "," Read.load) (.field p "len")
  Read.skip "}"
  return p

private def window : Read Window := do
  let n ← Read.after "(" primary
  let .field p "data" ← Read.after "?" Read.load | failure
  let offset ← Read.after "+ (size_t)" primary
  let stride ← if ← Read.accept "*" then Read.number else pure 1
  Read.equal (Read.after ":" Read.load) (.field p "data")
  Read.equal (Read.after "), (size_t)" primary) n
  Read.skip "}"
  return ⟨p,offset,n,stride⟩

private def literal (pointer : Bool) : Read Operand
  | .name "VV_LITERAL" :: .symbol "(" :: .name ty :: .symbol ")" :: .symbol "{" :: ts =>
    match ty with
    | "vv_bytes" =>
      let direct := Operand.borrow pointer <$> readOnly
      let child := Operand.child pointer false <$> window
      -- Try the parent first for the common direct descriptors.
      if ts matches .name _ :: _ | .symbol "(" :: .symbol "*" :: _ then
        (direct <|> child) ts
      else (child <|> direct) ts
    | "vv_mutbytes" => (Operand.child pointer true <$> window) ts
    | _ => none
  | _ => none

def operand : Tokens → Option (Operand × Tokens)
  | full@(.name "vv_arg_address" :: .symbol "(" :: ts) => do
    if let some (ty,p,tail) := Scalar.Parser.scalarTemporary full then return (.copy ty p,tail)
    let (value, .symbol ")" :: rest) ← literal true ts | none
    return (value,rest)
  | ts => literal false ts <|> (Scalar.Parser.actual ts).map fun (var,tail) => (.actual var,tail)

private def single : Read (Window → Option Cut) := do
  let .unary .logicalNot (.unary .logicalNot outside) ← Scalar.Parser.expression {} | failure
  Read.skip ")"
  let checks := terms outside
  return fun w => if checks == w.tests || checks == Window.bounds (.load (.outer (.field w.parent "len"))) w.start w.count
    then some ⟨w.start,w.count,none⟩ else none

private def pitched : Read (Window → Option Cut) := do
  let index ← Read.after "!(!(" primary
  let rows ← Read.after ">=" primary
  let .field parent "len" ← Read.after "|| !vv_rt_byte_windows_fit(" Read.load | failure
  let first ← Read.arg ","
  let width ← Read.arg ","
  let pitch ← Read.arg ","
  Read.expect "," rows
  Read.skip "))))"
  let offset := Expr.binary .add first (.binary .mul index pitch)
  return fun w => if w.parent == parent && w.start == offset && w.count == width
    then some ⟨first,width,some ⟨pitch,rows,index⟩⟩ else none

/-- Both the footprint test and member selection must describe the assigned literal. -/
def byteWindow (ts : Tokens) : Option (ByteWindow × String × String × Tokens) := do
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (cut,ts) ← single ts <|> pitched ts
  let (refused,ts) ← Scalar.Parser.jump ts
  let (.outer dst,.symbol "=" :: ts) ← Scalar.Parser.object {} ts | none
  let (.child false edit child,.symbol ";" :: ts) ← operand ts | none
  guard (child.stride == 1)
  let bounds ← cut child
  let (accepted,ts) ← Scalar.Parser.jump ts
  return (⟨dst,edit,child.parent,some bounds⟩,accepted,refused,ts)

def call (ts : Tokens) : Option (Site × Tokens) := do
  if let some (site,rest) := Scalar.Parser.invocationWith operand ts then return (⟨site,none⟩,rest)
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (test, .symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (label,ts) ← Scalar.Parser.jump ts
  let (site,rest) ← Scalar.Parser.invocationWith operand ts
  return (⟨site,some (test,label)⟩,rest)

end Parser
end Vive.C.Views.Call
