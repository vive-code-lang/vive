-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Preheader.Parser

/-! A hoisted span predicate writes a Boolean automatic object.
    Its name selects a unique position in the suffix of this
    worker. Packed block locals occupy temporary positions zero
    and one, preceding all flag positions. -/
namespace Vive.C.Views.Hoisted
open Scalar (Tokens Expr)

structure Set where
  name : String
  guard_ : Preheader.Guard
  target : String
  slot : Nat := 0
  deriving Repr, DecidableEq

def flag (n : Nat) := Expr.load (.temp (n+2))

def bit (b : Bool) : UInt64 := if b then 1 else 0

def write (vars : Vars) (s : Slots) (slot : Nat) (b : Bool) :=
  let i := vars.length+(slot+2)
  let all := s ++ Array.replicate (i+1-s.size) (some (.word 0))
  all.set! i (some (.word (bit b)))

def Set.run (t : Set) (vars : Vars) (s : Slots) :=
  (t.guard_.eval Preheader.standard (lookup vars s)).map fun k => write vars s t.slot k.isSome

def bind (decls : List String) : Expr → Expr
  | x@(.load (.outer (.name n))) => (decls.idxOf? n).elim x flag
  | .unary op a => .unary op (bind decls a)
  | .andAlso a b => .andAlso (bind decls a) (bind decls b)
  | .orElse a b => .orElse (bind decls a) (bind decls b)
  | e => e

def declarations : Tokens → List String × Tokens
  | .name "bool" :: .name flag_ :: .symbol "=" :: .name "false" :: .symbol ";" :: rest =>
    let (xs,tail) := declarations rest
    (flag_::xs,tail)
  | ts => ([],ts)

/-- The emitted conjunction is identical to the if predicate except
    for its semicolon terminator. Read its entire expression. -/
def Set.parse : Tokens → Option (Set × Tokens)
  | .symbol "{" :: .name "uint64_t" :: .name "laps" :: .symbol ";" :: .name n :: .symbol "=" :: rest => do
    guard (n != "laps")
    let tokens := rest.takeWhile (· != .symbol ";")
    let .symbol ";" :: .symbol "}" :: tail := rest.drop tokens.length | none
    let .name dest :: .symbol ":" :: _ := tail | none
    let (g,[]) ← Preheader.Guard.expression (tokens ++ [.symbol ")"]) | none
    return (⟨n,g,dest,0⟩,tail)
  | _ => none

end Vive.C.Views.Hoisted
