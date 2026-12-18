-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Inline logical conditionals select top-level delimiters, skipping
    those belonging to nested conditional values. -/
namespace Vive.Surface.Frame.Logical.Conditional

def nesting (depth : Nat) (word : String) :=
  if word == "if" then depth+1 else if word == "else" then depth-1 else depth

/-- A keyword at the start of an operand, such as `!fail` or
    `state.fail`, belongs to the predicate. -/
def followsValue (tokens : Array Token) (i : Nat) : Bool :=
  let prev := tokens[i-1]!.text
  let called := (prev == "try" || prev == "invoke") && tokens[i+1]?.any fun t => t.text == "(" || t.text == "<"
  let c := prev.back
  i > 1 && !called && (c.isAlphanum || ['_', ')', ']', '}', '?', '"', '`'].contains c)

def seek (tokens : Array Token) (words : List String) (i depth : Nat) : Option Nat :=
  if h : i < tokens.size then
    let word := tokens[i].text
    if depth == 0 && word != "if" && words.contains word && followsValue tokens i then some i
    else seek tokens words (i+1) (nesting depth word)
  else none
termination_by tokens.size - i

/-- The first token introduces the outer conditional. -/
def boundary (tokens : Array Token) (words : List String) := seek tokens words 1 0

end Vive.Surface.Frame.Logical.Conditional
