-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import Vive.Source.Rows

/-! Select the complete function and check its declaration before
passing the body tokens to the corresponding statement reader. -/
namespace Vive.C.Scalar

namespace Header

def preprocessing (condition : String → Option Bool) (stack : List Bool) (selected : List String) :
    List String → Option String
  | [] => if stack.isEmpty then some (String.intercalate "\n" selected.reverse) else none
  | line :: lines => do
    if let some b := condition line then return ← preprocessing condition (b :: stack) selected lines
    match line with
    | "#else" =>
      let b :: outer := stack | none
      preprocessing condition ((!b) :: outer) selected lines
    | "#endif" =>
      let _ :: outer := stack | none
      preprocessing condition outer selected lines
    | _ =>
      guard (!line.startsWith "#")
      preprocessing condition stack (if stack.all id then line :: selected else selected) lines

/-- Select the first matching declaration through its closing line. -/
def declaration (header : String) (opens : Substring → Bool) (stop : String) : Option String := do
  let first ← (Source.Rows.seek header opens {}).2
  let last ← (Source.Rows.seek header (· == stop.toSubstring) first.after).2
  return header.extract first.slice.startPos last.slice.stopPos

def source (condition : String → Option Bool) (header name : String) (returnType := "uint64_t") : Option String := do
  let start := s!"static inline {returnType} {name}(".toSubstring
  let text ← declaration header (fun row => (row.dropPrefix? start).isSome) "}"
  preprocessing condition [] [] (text.splitOn "\n")

-- Keep thunk creation and forcing separate so Lean lifts the thunk,
-- leaving the lexer call out of the module initializer.
@[noinline] private def fragment (text : String) : Thunk (Option Tokens) :=
  Thunk.mk fun _ => Lexer.tokenize text

private def matchFragment (expected : Thunk (Option Tokens)) (tokens : Tokens) : Option Tokens := do
  tokens.dropPrefix? (← expected.get)

/-- Tokenize a literal grammar fragment once, when its reader first runs. -/
@[inline] def consume (text : String) (tokens : Tokens) : Option Tokens :=
  matchFragment (fragment text) tokens

def complete (text : String) (tokens : Tokens) : Option Unit := do
  let tail ← consume text tokens
  guard tail.isEmpty

def functionTokens (header name params : String) (returnType := "bool")
    (profile : String → Option Bool := fun _ => none) : Option Tokens := do
  let text ← source profile header name returnType
  let ts ← Lexer.tokenize text
  consume ("static inline " ++ returnType ++ " " ++ name ++ "(" ++ params ++ ") {") ts

end Header
end Vive.C.Scalar
