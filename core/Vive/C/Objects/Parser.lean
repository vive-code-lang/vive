-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Loops
import Vive.C.Views.Worker.Calls

namespace Vive.C.Objects
namespace Parser
open Scalar (Tokens Expr Place)
open Scalar.Parser (jump)

open Read

private def staged (g : Guard) (ty : String) : Read Fragment := do
  if ← accept "value;" then
    let copies ← series move
    let check ← validation predicate
    let dst ← exterior
    return .read dst g ty copies check (← target "= value; }")
  if ← accept "value =" then
    let src ← exterior
    let copies ← after ";" (series move)
    return .write g (some (ty,src)) copies (← target "}")
  let dst ← after "*value = &" named
  let copies ← after ";" (series move)
  return .readLocal (.name dst) g ty copies (← target "}")

def project (g : Guard) : Tokens → Option Fragment := complete do
  let check ← validation inspection
  let dst ← publication
  let address ← location
  let count ← after "," number
  guard (count < 2^63)
  return .project dst g check address count (← target "};")

private def access (g : Guard) (ts : Tokens) :=
  match ts with
  | .symbol "{" :: .name ty :: tail => complete (staged g ty) tail <|> project g ts
  | _ => project g ts <|> complete (do return Fragment.write g none (← series move) (← jump)) ts

def fill : Tokens → Option Fragment := complete do
  let (id,n) ← control
  let scope : Scalar.Parser.Scope := {names := [id]}
  let .load (.outer (.field dst "data")) ← Scalar.Parser.operand scope | failure
  equal (after "[" named) id
  let .outer src ← after "] =" (Scalar.Parser.object scope) | failure
  return .fill dst src n (← target ";")

private def address (view : Place) (off : Expr) : Read Unit := do
  equal (field "data") view
  equal (after "+" operand) off

private def capacity (src : Place) (off : Expr) : Read Expr := do
  let count ← operand
  equal (after "> (" (field "len")) src
  equal (after "-" operand) off
  skip ")"
  return count

private def opening (src : Place) (off count : Expr) : Read (Core.ObjectShape.OpenMode × Option String) := do
  if ← accept ")" then return (.same,none)
  if ← accept "||" then
    equal operand count
    let ty ← after "> SIZE_MAX / sizeof(" named
    skip "))"
    return (.toBytes,some ty)
  let ty ← after "/ sizeof(" named
  equal (after ") || (" operand) count
  after "&& (uintptr_t)(" (address src off)
  equal (after ") % alignof(" named) ty
  skip ")))"
  return (.fromBytes,some ty)

private def scale : Read String := do
  let ty ← after "* sizeof(" named
  skip ")"
  return ty

private def descriptor (src : Place) (off count : Expr) (mode : Core.ObjectShape.OpenMode)
    (unit : Option String) : Read (Publication × String × String) := do
  let dst ← publication
  equal (after "(" operand) count
  after "?" (address src off)
  let ty ← if mode = .fromBytes then liftM unit else scale
  guard (unit.all (· == ty))
  equal (after ":" (field "data")) src
  equal (after "), (size_t)" operand) count
  if mode = .toBytes then equal scale ty
  return (dst,ty,← target "};")

/-- A byte result scales both offset and length using the element type
    named in the overflow check. Every mode preserves the tested operands. -/
def window : Tokens → Option Fragment := complete do
  let off ← after "if (" operand
  let src ← after ">" (field "len")
  let count ← after "||" (capacity src off)
  let (mode,unit) ← opening src off count
  let no ← jump
  let (dst,ty,yes) ← descriptor src off count mode unit
  return .window dst src off count ty mode yes no

private def reborrow : Tokens → Option Fragment := complete do
  let dst ← object
  let arg ← after "=" Views.Call.Parser.operand
  let yes ← target ";"
  match arg with
  | .actual ⟨src,false⟩ => return .reborrow dst src false yes
  | .borrow false src => return .reborrow dst src true yes
  | _ => failure

private def unread : Read Place := do
  let src ← after "vv_compact_unread(&" exterior
  skip ")"
  return src

def resident : Read (Place × StorageRange) := do
  if let some src ← optional (field "data") then
    return (src,.fixed (← after "," number))
  if let some src ← optional (field "len") then
    equal (after "?" (field "data")) src
    equal (after ": NULL," (field "len")) src
    return (src,.initialized)
  let src ← unread
  equal (after "? (const uint8_t *)" (field "data")) (.field src "storage")
  equal (after "+" (field "read")) src
  let elem ← scale
  equal (after ": NULL," unread) src
  return (src,.unread elem)

def whole : Tokens → Option Fragment := complete do
  let ⟨dst,"vv_slice"⟩ ← publication | failure
  let (src,span) ← resident
  return .whole dst src span (← target "};")

def fragment (ts : Tokens) : Option Fragment :=
  match ts with
  | .name "for" :: _ => fill ts
  | .name "if" :: _ =>
    match indexed ts with
    | some (g,rest) => access g rest
    | none => window ts
  | _ => reborrow ts <|> whole ts

def parse (text : String) := (Scalar.Lexer.tokenize text).bind fragment

end Parser

end Vive.C.Objects
