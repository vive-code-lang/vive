-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Syntax
import Vive.C.Mapped.Worker.Parser.Expressions
import Vive.C.Storage.Parser.Block

/-! A vector transfer compares the length of the same descriptor used
for the access. Its guarded branch precedes the increment, decrement
or call to the release helper. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (part place)
open Scalar (Tokens)
open Scalar.Header (consume)
open Scalar.Parser (jump)

private inductive Test where
  | available | nonempty | empty
  deriving DecidableEq

private def condition (vs : Vars) : Scalar.Expr → Option (Test × Nat)
  | .binary .lt (.load (.outer (.field p "len"))) (.load (.outer (.field q "cap"))) => do
    guard (p = q)
    return (.available,← vs.id? p)
  | .binary .ne (.load (.outer (.field p "len"))) (.literal .int 0) => do return (.nonempty,← vs.id? p)
  | .binary .eq (.load (.outer (.field p "len"))) (.literal .int 0) => do return (.empty,← vs.id? p)
  | _ => none

private abbrev Guard := Option ((Test × Nat) × String)

private def failure (vs : Vars) (ts : Tokens) : Option (Guard × Tokens) := do
  let .name "if" :: .symbol "(" :: ts := ts | return (none,ts)
  let (.unary .logicalNot e,.symbol ")" :: ts) ← Scalar.Parser.expression {} ts | none
  let (no,ts) ← jump ts
  return (some (← condition vs e,no),ts)

private def Guard.branch (h : Guard) (t : Test) (i : Nat) : Option (Option String) :=
  match h with
  | none => some none
  | some (tested,no) => if tested = (t,i) then some (some no) else none

def cells (vs : Vars) (ts : Tokens) (item : String := "uint64_t") : Option (Nat × Tokens) := do
  let ts ← consume ("((" ++ item ++ " *)") ts
  let (i,ts) ← part vs "data" ts
  return (i,← consume ")[" ts)

private def tailCell (item : String) (vs : Vars) (ts : Tokens) : Option (Nat × Tokens) := do
  let (i,ts) ← cells vs ts item
  let (j,ts) ← part vs "len" ts
  guard (i = j)
  return (i,← consume "++]" ts)

private def put (item : String) (vs : Vars) (h : Guard) (ts : Tokens) : Option (Operation × Tokens) := do
  let ((i,p),ts) ← match ts with
    | .symbol "{" :: ts => do
      let (values,ts) ← C.Storage.Parser.snapshot item (tailCell item vs) place ts
      pure (values,← consume "}" ts)
    | ts => do
      let (i,ts) ← tailCell item vs ts
      let (p,ts) ← place (← consume "=" ts)
      pure ((i,p),← consume ";" ts)
  let (y,ts) ← jump ts
  return (.put i (← vs.id? p) y (← h.branch .available i),ts)

private def take (item : String) (vs : Vars) (h : Guard) (ts : Tokens) : Option (Operation × Tokens) := do
  let (p,.symbol "=" :: ts) ← place ts | none
  let (i,.symbol "--" :: ts) ← cells vs ts item | none
  let (j,ts) ← part vs "len" ts
  guard (i = j)
  let (y,ts) ← jump (← consume "];" ts)
  return (.take i (← vs.id? p) y (← h.branch .nonempty i),ts)

private def empty (vs : Vars) (h : Guard) (ts : Tokens) : Option (Operation × Tokens) := do
  let ts ← consume "vv_buffer_free(&" ts
  let (p,ts) ← place ts
  let i ← vs.id? p
  let (y,ts) ← jump (← consume ");" ts)
  return (.releaseEmpty i y (← h.branch .empty i),ts)

def transfer (vs : Vars) (ts : Tokens) (item : String := "uint64_t") : Option (Operation × Tokens) := do
  let (h,ts) ← failure vs ts
  put item vs h ts <|> take item vs h ts <|> empty vs h ts

end Vive.C.Mapped.Vectors.Parser
