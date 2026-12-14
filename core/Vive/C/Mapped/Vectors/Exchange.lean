-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Transfers

/-! The two lvalues in an exchange appear twice, first as the saved
and replacement values, then as destinations. The branch must
validate the same indices against the same vector length. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (place operand)
open Scalar (Expr)
open Read (skip after equal)

private structure Element where
  src : Nat
  index : Expr
  deriving DecidableEq

private def item (vs : Vars) : Read Element := do
  let i ← cells vs "uint64_t"
  let x ← Scalar.Parser.expression {}
  skip "]"
  return ⟨i,x⟩

private inductive Location where
  | slot (i : Nat)
  | item (at_ : Element)
  deriving DecidableEq

private def actual (vs : Vars) : Read Location := do
  if let some b ← optional (item vs) then return .item b
  let p ← place
  return .slot (← liftM (vs.id? p))

private def statements (vs : Vars) : Read (Element × Location) := do
  let name ← after "{ uint64_t" Read.named
  guard (Scalar.Lexer.identifier name && vs.all (·.name != name))
  let a ← after "=" (item vs)
  equal (after ";" (item vs)) a
  let b ← after "=" (actual vs)
  equal (after ";" (actual vs)) b
  equal (after "=" Read.named) name
  skip "; }"
  return (a,b)

private def locations (vs : Vars) (a : Element) (other : Location) : Option (Target × Expr) := do
  let v ← vs.slot? a.src
  let size := Expr.load (.outer (.field v.place "len"))
  let test := Expr.binary .lt a.index size
  match other with
  | .slot i => return (.slot i,test)
  | .item b =>
    guard (a.src = b.src)
    return (.cell (← operand vs b.index),.andAlso test (.binary .lt b.index size))

def exchange (vs : Vars) (cond : Expr) (no : String) : Read Operation := do
  let (a,b) ← statements vs
  let (dst,test) ← liftM (locations vs a b)
  guard (cond = test)
  return .exchange a.src (← liftM (operand vs a.index)) dst (← Scalar.Parser.jump) no

end Vive.C.Mapped.Vectors.Parser
