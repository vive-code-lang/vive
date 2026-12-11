-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Rotation.Body
import Vive.C.Scalar.Header
import Vive.C.Scalar.Parser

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
  let active ← Header.preprocessing (profile.condition symbol) [] [] (src.splitOn "\n")
  expand symbol profile.native (← Lexer.tokenize active)

namespace Parser
open Scalar.Parser (expression action jump fragment)

private def startDecl (t : CType) (i : Nat) : Tokens → Option Tokens
  | .name "const" :: .name type_ :: .name id :: .symbol "=" :: ts => do
    guard (CType.parse? type_ = some t ∧ names[i]? = some id)
    return ts
  | _ => none

private def decl (t : CType) (i : Nat) (tokens : Tokens) : Option (Expr × Tokens) := do
  let (value,.symbol ";" :: rest) ← expression (scope (i+1)) (← startDecl t i tokens) | none
  return (value,rest)

private def test : Tokens → Option (Expr × Tokens)
  | .name "if" :: .symbol "(" :: ts => do
    let (v,.symbol ")" :: .symbol "{" :: tail) ← expression (scope 5) ts | none
    return (v,tail)
  | _ => none

def prelude (ts : Tokens) : Option (Prelude × Tokens) := do
  let .symbol "{" :: ts := ts | none
  let (a,.symbol "," :: .name "count" :: .symbol "=" :: ts) ← expression (scope 1) (← startDecl .u64 0 ts) | none
  let (b,.symbol ";" :: ts) ← expression (scope 2) ts | none
  let (dist,ts) ← decl .u32 2 ts
  let (shift_,ts) ← decl .u32 3 ts
  let (high_,ts) ← decl .u64 4 ts
  let (cond_,ts) ← test ts
  return (⟨a,b,dist,shift_,high_,cond_⟩,ts)

private def lane (w : WordWidth) (left : Bool) (tokens : Tokens) : Option (Lane × Tokens) := do
  let ts ← startDecl (ty w) 7 tokens
  if let .name name :: .symbol "(" :: rest := ts then
    if name == builtin w left then
      let (v,.symbol "," :: rest) ← expression (scope 8) rest | none
      let (k,.symbol ")" :: .symbol ";" :: tail) ← expression (scope 8) rest | none
      return (.builtin left v k,tail)
  let (v,.symbol ";" :: tail) ← expression (scope 8) ts | none
  return (.scalar v,tail)

def finish (w : WordWidth) (left : Bool) (ts : Tokens) : Option (Finish × Place × Tokens) := do
  let (cond_,ts) ← test ts
  let (low_,ts) ← decl (ty w) 5 ts
  let (k,ts) ← decl .u32 6 ts
  let (rot,ts) ← lane w left ts
  let (.assign (.outer dst) yes,.symbol "}" :: .name "else" :: ts) ← action (scope 8) ts | none
  let (.assign (.outer dest) no,tail) ← action (scope 5) ts | none
  guard (dst = dest)
  return (⟨cond_,low_,k,rot,yes,no⟩,dst,tail)

def body (w : WordWidth) (left : Bool) (ts : Tokens) : Option (Body × Tokens) := do
  let (setup,ts) ← prelude ts
  let (rows,ts) := Scalar.Parser.actions (scope 5) (.count 4) ts
  let (end_,dest,ts) ← finish w left ts
  let (label_,.symbol "}" :: .symbol "}" :: rest) ← jump ts | none
  return (⟨setup,rows,end_,dest,label_⟩,rest)

end Parser

structure Code where
  sped : Option Body
  fallback : Fragment
  deriving Repr, DecidableEq

def parse (w : WordWidth) (left : Bool) (profile : Profile) (src : String) : Option Code := do
  let tokens ← tokenize w left profile src
  let (fast,ts) ← if profile.fast then do
      let (code,ts) ← Parser.body w left tokens
      pure (some code,ts)
    else pure (none,tokens)
  let (frag,[]) ← Scalar.Parser.fragment ts | none
  return ⟨fast,frag⟩

def Code.exec (c : Code) (w : WordWidth) (addr : Address) (store : Store) (known : Expr → Bool) : Option Exit :=
  let ordinary := fun s => c.fallback.exec addr s
  match c.sped with
  | none => ordinary store
  | some b => b.eval w addr store known ordinary

end Vive.C.Scalar.Rotation
