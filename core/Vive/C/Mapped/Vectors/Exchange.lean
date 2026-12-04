-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Transfers

/-! The two lvalues in an exchange appear twice, first as the saved
and replacement values, then as destinations. The branch must
validate the same indices against the same vector length. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (place operand)
open Scalar (Tokens Expr)
open Scalar.Header (consume)

private structure Element where
  src : Nat
  index : Expr
  deriving DecidableEq

private def item (vs : Vars) (ts : Tokens) : Option (Element × Tokens) := do
  let (i,ts) ← cells vs ts
  let (x,.symbol "]" :: ts) ← Scalar.Parser.expression {} ts | none
  return (⟨i,x⟩,ts)

private inductive Location where
  | slot (i : Nat)
  | item (at_ : Element)
  deriving DecidableEq

private def actual (vs : Vars) (ts : Tokens) : Option (Location × Tokens) := do
  if let some (b,ts) := item vs ts then return (.item b,ts)
  let (p,ts) ← place ts
  return (.slot (← vs.id? p),ts)

private def statements (vs : Vars) (ts : Tokens) : Option (Element × Location × Tokens) := do
  let .name name :: .symbol "=" :: ts ← consume "{ uint64_t" ts | none
  guard (Scalar.Lexer.identifier name && vs.all (·.name != name))
  let (a,.symbol ";" :: ts) ← item vs ts | none
  let (a',.symbol "=" :: ts) ← item vs ts | none
  let (b,.symbol ";" :: ts) ← actual vs ts | none
  let (b',.symbol "=" :: .name temp :: ts) ← actual vs ts | none
  guard (a = a' ∧ b = b' ∧ name = temp)
  return (a,b,← consume "; }" ts)

private def locations (vs : Vars) (a : Element) (other : Location) : Option (Target × Expr) := do
  let v ← vs.slot? a.src
  let size := Expr.load (.outer (.field v.place "len"))
  let test := Expr.binary .lt a.index size
  match other with
  | .slot i => return (.slot i,test)
  | .item b =>
    guard (a.src = b.src)
    return (.cell (← operand vs b.index),.andAlso test (.binary .lt b.index size))

def exchange (vs : Vars) (ts : Tokens) : Option (Operation × Tokens) := do
  let .name "if" :: .symbol "(" :: ts := ts | none
  let (.unary .logicalNot cond,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (no,ts) ← Scalar.Parser.jump ts
  let (a,b,ts) ← statements vs ts
  let (dst,test) ← locations vs a b
  guard (cond = test)
  let (yes,ts) ← Scalar.Parser.jump ts
  return (.exchange a.src (← operand vs a.index) dst yes no,ts)

end Vive.C.Mapped.Vectors.Parser
