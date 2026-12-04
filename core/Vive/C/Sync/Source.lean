-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Source

/-! Select the supplied C runtime’s typedefs, pointer recovery functions and boolean provider definitions. The macro reader handles identifier arguments and token pasting after line splicing. It obtains each update function from its actual definition and invocation in the runtime source. -/
namespace Vive.C.Sync

open Scalar (Token Tokens)
namespace Source

private def chunk (end_ : String → Bool) (lines : List String) : Option Tokens := do
  let (rows,last :: _) := lines.span (!end_ ·) | none
  Scalar.Lexer.tokenize (String.intercalate "\n" (rows ++ [last]))

def declarations (read : Tokens → Option α) : List String → Option α
  | [] => none
  | s::ss =>
    let found := if s == "typedef struct {" then (chunk (·.startsWith "}") (s::ss)).bind read else none
    found <|> declarations read ss

/-- Check that the integer handle is converted back into a pointer
    of the same structure type without a displacement. -/
def pointer (text alias : String) : Option String := do
  let head := "static " ++ alias ++ " *"
  let ts ← chunk (· == "}") ((text.splitOn "\n").dropWhile (!·.startsWith head))
  let .name fn :: .symbol "(" :: .name "uint64_t" :: .name k :: rest ← Scalar.Header.consume head ts | none
  guard (Scalar.Lexer.identifier fn && Scalar.Lexer.identifier k && fn != k && k != alias)
  Scalar.Header.complete (") { return (" ++ alias ++ " *)(uintptr_t)" ++ k ++ "; }") rest
  return fn

structure Macro where
  name : String
  parameter : String
  body : Tokens
  deriving Repr, DecidableEq

def macroLine (line : String) : Option Macro := do
  guard (line.startsWith "#define ")
  let source := line.drop 8
  let words ← (source.splitOn "##").mapM Scalar.Lexer.tokenize
  let .name name :: .symbol "(" :: .name arg :: .symbol ")" :: body := List.intercalate [.symbol "##"] words | none
  guard (source.startsWith (name ++ "(") && Scalar.Lexer.identifier name && Scalar.Lexer.identifier arg)
  return ⟨name,arg,body⟩

private def substitute (name value : String) : Token → Token
  | .name s => .name (if s = name then value else s)
  | t => t

private def joined : Tokens → Option Tokens
  | [] => some []
  | .name lhs :: .symbol "##" :: .name rhs :: rest => (joined rest).map (.name (lhs ++ rhs) :: ·)
  | .symbol "##" :: _ => none
  | t :: ts => (joined ts).map (t :: ·)

def Macro.expand (m : Macro) (line : String) : Option Tokens := do
  guard (line.startsWith m.name)
  let [.name name,.symbol "(",.name arg,.symbol ")"] ← Scalar.Lexer.tokenize line | none
  guard (name == m.name && Scalar.Lexer.identifier arg)
  joined (m.body.map (substitute m.parameter arg))

/-- Each invocation uses a preceding macro definition. The caller
    supplies active source with conventional C11 standard macros. -/
def applications (bound : List Macro) : List String → List Tokens
  | [] => []
  | line :: rest =>
    if let some m := macroLine line then applications (m::bound) rest
    else if line.startsWith "#undef " then applications (bound.filter (·.name != line.drop 7)) rest
    else (bound.findSome? (·.expand line)).toList ++ applications bound rest

def instances (text : String) := applications [] ((text.replace "\\\n" "").splitOn "\n")

def body (text symbol : String) : Option Tokens :=
  (Callback.hostDefinition text symbol).bind Scalar.Lexer.tokenize <|>
    (instances text).find? (fun ts => ts.take 2 == [.name "bool",.name symbol])

end Source

end Vive.C.Sync
