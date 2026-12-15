-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Syntax
import Vive.C.Service.Profile
import Vive.C.Reader
import Vive.C.Storage.Parser.Control

/-!
# Selecting runtime source in the observed and ordinary builds

Preprocess the supplied header using the C service's observation
flag. Read complete function definitions, including qualified
result and parameter types, through the worker token parser.
-/
namespace Vive.C.Service.Runtime

namespace Parser
open Scalar (Tokens)
open Storage (Term)

/-- Runtime files use the observation flag and, for a header, its guard. -/
def active (text : String) (mode : Bool) (header : Option String := none) : Option Preprocessor.Source := do
  let flags := Profile.macros { observe := mode }
  let src ← Preprocessor.selectFrom {builtin := fun _ => none} flags text
  let expected := header.elim flags fun name => (name,"") :: flags
  guard (src.macros == expected && src.names == expected.map Prod.fst)
  return src

private def enclosing (tokenize : String → Option Tokens) (rev : Tokens) : Nat → List String → Option Tokens
  | _,[] => none
  | depth,s::ss => do
    let ts ← tokenize s
    let opened := depth + ts.count (.symbol "{")
    let closed := ts.count (.symbol "}")
    if opened == closed && opened > 0 then return rev.reverseAux ts
    else enclosing tokenize (ts.reverseAux rev) (opened-closed) ss

def chunk (lines : List String) (head : String) (tokenize := Scalar.Lexer.tokenize) : Option Tokens := do
  enclosing tokenize [] 0 (← locate none lines)
where
  locate (hit : Option (List String)) : List String → Option (List String)
    | [] => hit
    | body@(line :: rest) =>
      if !line.startsWith head then locate hit rest
      else if hit.isSome then none
      else locate (some body) rest

def definition (lines : List String) (head args : String) (tokenize := Scalar.Lexer.tokenize) : Option Tokens := do
  let head := head ++ "("
  let tokens ← chunk lines head tokenize
  Scalar.Header.consume (head ++ args ++ ") {") tokens

/-- Consume the whole definition, including its final closing brace. -/
def functionBody (ls : List String) (head args : String) (read : Read α) (tokenize := Scalar.Lexer.tokenize) : Option α := do
  Read.complete (read <* Read.skip "}") (← definition ls head args tokenize)

inductive LocalTerm where
  | decl (name : String) (src : Term)
  | return_ (value : Term)

abbrev Statement := Storage.Control.Statement LocalTerm

private def piece : Tokens → Option (LocalTerm × Tokens)
  | .name "bool" :: .name id :: .symbol "=" :: rest => do
    let (expr,.symbol ";" :: rest) ← Storage.Parser.expression rest | none
    return (.decl id expr,rest)
  | .name "return" :: rest => do
    let (expr,.symbol ";" :: rest) ← Storage.Parser.expression rest | none
    return (.return_ expr,rest)
  | _ => none

def sequence : Statement → List Statement
  | .seq a b => sequence a ++ sequence b
  | .nil => []
  | stmt => [stmt]

def body (ls : List String) (method : Method) : Option (List Statement) := do
  let head := "static " ++ method.result ++ " " ++ method.symbol
  let tokens ← definition ls head method.parameters
  return sequence (← Storage.Parser.control piece tokens)

end Parser

end Vive.C.Service.Runtime
