-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Header.Tokens
import Vive.C.Scalar.Parser

/-! Read literal tokens and operands in workers and runtime helpers.
    Alternatives restart at the original token suffix. -/
namespace Vive.C
open Scalar
abbrev Read := TokenReader

namespace Read

/-- Require the reader to finish at the end of the input. -/
@[inline] def complete (read : Read α) (ts : Tokens) : Option α := do
  let (item,[]) ← read ts | none
  return item

-- Inlining lets the header reader tokenize a literal only once.
@[inline] def skip (s : String) : Read Unit := fun ts => (Header.consume s ts).map ((),·)
@[inline] def after (s : String) (read : Read α) : Read α := fun ts => (Header.consume s ts).bind read
@[inline] def arg (s : String) : Read Expr := after s (Parser.expression {})
@[inline] def equal [BEq α] (read : Read α) (x : α) : Read Unit := do guard ((← read) == x)
@[inline] def expect (s : String) (e : Expr) := equal (arg s) e

@[inline] def target (s : String) : Read String := after s Parser.jump

/-- Match a runtime helper's signature, body and closing brace. -/
@[inline] def function (header result name params : String) (read : Read α) : Option α := do
  complete (read <* skip "}") (← Header.functionTokens header name params result)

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

def wordConstant : Read Nat
  | .name "UINT64_C" :: .symbol "(" :: .number i :: .symbol ")" :: ts =>
    if i < 2^64 then some (i,ts) else none
  | _ => none

def named : Read String := do
  let .name s ← next | failure
  return s

def many (read : Read α) : Read (List α) := fun ts => some (TokenReader.many read ts)

/-- A worker's slot name must remain visible through the prelude. -/
def visible (locals : List String) : Place → Bool
  | .name id | .deref (.name id) => !locals.contains id
  | _ => false

end Read
end Vive.C
