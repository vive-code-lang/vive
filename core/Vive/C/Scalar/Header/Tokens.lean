-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import Vive.Source.Rows

/-! Select the complete function and check its declaration before
passing the body tokens to the corresponding statement reader. -/
namespace Vive.C.Scalar

namespace Header

def preprocessing (condition : String → Option Bool) (stack : List Bool) (selected : List String) :
    List String → Option (List String)
  | [] => if stack.isEmpty then some selected.reverse else none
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

def activeLines (condition : String → Option Bool) (text : String) :=
  preprocessing condition [] [] (Source.Rows.fields text).toList

def activeText (condition : String → Option Bool) (text : String) :=
  (activeLines condition text).map (String.intercalate "\n")

/-- Select the first matching declaration through its closing line. -/
private def declaration (header : String) (opens : Substring → Bool) (stop : String) : Option String := do
  let first ← (Source.Rows.seek header opens {}).2
  let endLine := stop.toSubstring
  let last ← (Source.Rows.seek header (· == endLine) first.after).2
  return header.extract first.slice.startPos last.slice.stopPos

/-- A function starts with the supplied signature and ends with a
    closing brace on a line of its own. -/
def functionText (header start : String) : Option String :=
  let head := start.toSubstring
  declaration header (fun row => (row.dropPrefix? head).isSome) "}"

def source (condition : String → Option Bool) (header name : String) (returnType := "uint64_t") : Option String := do
  let text ← functionText header s!"static inline {returnType} {name}("
  activeText condition text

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

/-- Match a complete data declaration with exact opening and closing
    lines and profile-dependent fields. -/
def layout (header tag fields stop : String) (profile : String → Option Bool := fun _ => none) : Option Unit := do
  let first := tag.toSubstring
  let text ← declaration header (· == first) stop
  let text ← activeText profile text
  complete (tag ++ " " ++ fields ++ " " ++ stop) (← Lexer.tokenize text)

def structLayout (header name fields : String) (profile : String → Option Bool := fun _ => none) :=
  layout header ("typedef struct " ++ name ++ " {") fields ("} " ++ name ++ ";") profile

def functionTokens (header name params : String) (returnType := "bool")
    (profile : String → Option Bool := fun _ => none) : Option Tokens := do
  let text ← source profile header name returnType
  let ts ← Lexer.tokenize text
  consume ("static inline " ++ returnType ++ " " ++ name ++ "(" ++ params ++ ") {") ts

end Header
end Vive.C.Scalar
