-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens
import Vive.C.Scalar.Parser

/-! Read a literal prefix and a scalar operand in a view worker.
    Alternatives restart at the original token suffix. -/
namespace Vive.C.Views
open Scalar
abbrev Read := TokenReader

namespace Read

-- Inlining lets the header reader tokenize a literal only once.
@[inline] def skip (s : String) : Read Unit := fun ts => (Header.consume s ts).map ((),·)
@[inline] def after (s : String) (read : Read α) : Read α := fun ts => (Header.consume s ts).bind read
@[inline] def arg (s : String) : Read Expr := after s (Parser.expression {})
@[inline] def expect (s : String) (e : Expr) : Read Unit := do guard ((← arg s) == e)

@[inline] def target (s : String) : Read String := after s Parser.jump

/-- Leave the scalar header label for the ordinary worker reader. -/
def label : Read String := do
  let .name l :: .symbol ":" :: _ ← get | failure
  return l

@[inline] def accept (s : String) : Read Bool := do return (← optional (skip s)).isSome

def load : Read Place := do
  let .load (.outer p) ← Parser.operand {} | failure
  return p

def object : Read Place := do
  let .outer p ← Parser.object {} | failure
  return p

def next : Read Token
  | t :: rest => some (t,rest)
  | _ => none

def number : Read Nat := do
  let .number n ← next | failure
  return n

def named : Read String := do
  let .name s ← next | failure
  return s

/-- A worker's slot name must remain visible through the prelude. -/
def visible (locals : List String) : Place → Bool
  | .name id | .deref (.name id) => !locals.contains id
  | _ => false

end Read
end Vive.C.Views
