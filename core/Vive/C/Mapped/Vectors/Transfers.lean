-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Mapped.Vectors.Syntax
import Vive.C.Mapped.Worker.Parser.Expressions
import Vive.C.Storage.Parser.Block
import Vive.C.Reader

/-! A vector transfer compares the length of the same descriptor used
for the access. Its guarded branch precedes the increment, decrement
or call to the release helper. -/
namespace Vive.C.Mapped.Vectors.Parser

open Body (Vars)
open Body.Parser (part place)
open Read (skip after equal target)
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

private def Guard.branch (h : Guard) (t : Test) (i : Nat) : Option (Option String) :=
  match h with
  | none => some none
  | some (tested,no) => if tested = (t,i) then some (some no) else none

def cells (vs : Vars) (item : String) : Read Nat :=
  after ("((" ++ item ++ " *)") (part vs "data") <* skip ")["

private def tailCell (item : String) (vs : Vars) : Read Nat := do
  let i ← cells vs item
  equal (part vs "len") i
  skip "++]"
  return i

private def put (item : String) (vs : Vars) (h : Guard) : Read Operation := do
  let (i,p) ← if ← Read.accept "{" then
    C.Storage.Parser.snapshot item (tailCell item vs) place <* skip "}"
  else do
    let i ← tailCell item vs
    pure (i,← after "=" place <* skip ";")
  return .put i (← liftM (vs.id? p)) (← jump) (← liftM (h.branch .available i))

private def take (item : String) (vs : Vars) (h : Guard) : Read Operation := do
  let p ← place
  let i ← after "=" (cells vs item)
  equal (after "--" (part vs "len")) i
  return .take i (← liftM (vs.id? p)) (← target "];") (← liftM (h.branch .nonempty i))

private def empty (vs : Vars) (h : Guard) : Read Operation := do
  let p ← after "vv_buffer_free(&" place
  let i ← liftM (vs.id? p)
  return .releaseEmpty i (← target ");") (← liftM (h.branch .empty i))

def transfer (item : String) (vs : Vars) (check : Option (Scalar.Expr × String)) : Read Operation := do
  let h ← check.mapM fun (e,no) => do return (← liftM (condition vs e),no)
  put item vs h <|> take item vs h <|> empty vs h

end Vive.C.Mapped.Vectors.Parser
