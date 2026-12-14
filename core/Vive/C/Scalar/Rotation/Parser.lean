-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Rotation.Body
import Vive.C.Scalar.Header
import Vive.C.Reader

/-! Read both feature choices of the actual C rotation and the
    ordinary statement following its optional prefix. -/
namespace Vive.C.Scalar.Rotation
open Core.IR (WordWidth)

def builtin (w : WordWidth) (left : Bool) :=
  "__builtin_rotate" ++ (if left then "left" else "right") ++ toString w.bits

def optimize := "defined(__OPTIMIZE__) && (defined(__clang__) || (defined(__GNUC__) && !defined(__OPTIMIZE_SIZE__)))"

structure Profile where
  fast : Bool
  native : Bool
  deriving DecidableEq, Repr

def Profile.condition (profile : Profile) (symbol s : String) : Option Bool :=
  if s == "#if " ++ optimize then some profile.fast
  else if s == "#if VV_HAS_BUILTIN(" ++ symbol ++ ")" then some profile.native
  else none

def expand (symbol : String) (present : Bool) : Tokens → Option Tokens
  | [] => some []
  | .name "VV_HAS_BUILTIN" :: .symbol "(" :: .name op :: .symbol ")" :: rest => do
    guard (symbol == op)
    return .number (if present then 1 else 0) :: (← expand symbol present rest)
  | t :: rest => do return t :: (← expand symbol present rest)

def tokenize (w : WordWidth) (left : Bool) (profile : Profile) (src : String) : Option Tokens := do
  let symbol := builtin w left
  let active ← Header.activeText (profile.condition symbol) src
  expand symbol profile.native (← Lexer.tokenize active)

namespace Parser
open Scalar.Parser (expression action jump fragment)

private def startDecl (t : CType) (i : Nat) : Read Unit := do
  let name ← Read.after "const" Read.named
  guard (CType.parse? name == some t && names[i]? == some (← Read.named))
  Read.skip "="

private def decl (t : CType) (i : Nat) : Read Expr :=
  startDecl t i *> expression (scope (i+1)) <* Read.skip ";"

private def test : Read Expr := Read.after "if (" (expression (scope 5)) <* Read.skip ") {"

def prelude : Read Prelude := do
  Read.after "{" (startDecl .u64 0)
  let a ← expression (scope 1)
  let b ← Read.after ", count =" (expression (scope 2))
  Read.skip ";"
  return ⟨a,b,← decl .u32 2,← decl .u32 3,← decl .u64 4,← test⟩

private def lane (w : WordWidth) (left : Bool) : Read Lane := do
  startDecl (ty w) 7
  let operand := expression (scope 8)
  let native := Read.equal Read.named (builtin w left) *> Read.skip "("
  if (← optional native).isSome then
    let (v,k) ← TokenReader.argumentPair operand
    return .builtin left v k
  return .scalar (← operand)

def finish (w : WordWidth) (left : Bool) : Read (Finish × Place) := do
  let cond_ ← test
  let low_ ← decl (ty w) 5
  let k ← decl .u32 6
  let rot ← lane w left
  let .assign (.outer dst) yes ← Read.after ";" (action (scope 8)) | failure
  let .assign (.outer dest) no ← Read.after "} else" (action (scope 5)) | failure
  guard (dst = dest)
  return (⟨cond_,low_,k,rot,yes,no⟩,dst)

def body (w : WordWidth) (left : Bool) : Read Body := do
  let setup ← prelude
  let rows ← fun ts => some (Scalar.Parser.actions (scope 5) (.count 4) ts)
  let (end_,dest) ← finish w left
  let label_ ← jump
  Read.skip "} }"
  return ⟨setup,rows,end_,dest,label_⟩

end Parser

structure Code where
  sped : Option Body
  fallback : Fragment
  deriving Repr, DecidableEq

def parse (w : WordWidth) (left : Bool) (profile : Profile) (src : String) : Option Code := do
  let tokens ← tokenize w left profile src
  Read.complete (do
    let fast ← if profile.fast then some <$> Parser.body w left else pure none
    return ⟨fast,← Scalar.Parser.fragment⟩) tokens

def Code.exec (c : Code) (w : WordWidth) (addr : Address) (store : Store) (known : Expr → Bool) : Option Exit :=
  let ordinary := fun s => c.fallback.exec addr s
  match c.sped with
  | none => ordinary store
  | some b => b.eval w addr store known ordinary

end Vive.C.Scalar.Rotation
