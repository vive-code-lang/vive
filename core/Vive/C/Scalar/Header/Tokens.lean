-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import Vive.Source.Rows

/-! Select the complete function and check its declaration before
passing the body tokens to the corresponding statement reader. -/
namespace Vive.C.Scalar

/-- Consume a complete token prefix in one pass, returning the original suffix. -/
def Tokens.dropPrefix? : Tokens → Tokens → Option Tokens
  | ts, [] => some ts
  | tok :: ts, want :: more => if tok == want then Tokens.dropPrefix? ts more else none
  | [], _ => none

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

/-- Only the first matching definition, through its closing brace on
    a line of its own, is split into lines for preprocessing. -/
def source (condition : String → Option Bool) (header name : String) (returnType := "uint64_t") : Option String := do
  let start := s!"static inline {returnType} {name}(".toSubstring
  let first ← (Source.Rows.seek header (fun row => (row.dropPrefix? start).isSome) {}).2
  let last ← (Source.Rows.seek header (· == "}".toSubstring) first.after).2
  let text := header.extract first.slice.startPos last.slice.stopPos
  preprocessing condition [] [] (text.splitOn "\n")

def consume (text : String) (tokens : Tokens) : Option Tokens := do
  tokens.dropPrefix? (← Lexer.tokenize text)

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
