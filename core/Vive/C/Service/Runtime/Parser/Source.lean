-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Syntax
import Vive.C.Service.Profile
import Vive.C.Scalar.Header.Tokens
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

private def enclosing (tokenize : String → Option Tokens) : Nat → List String → Option Tokens
  | _,[] => none
  | depth,s::ss => do
    let ts ← tokenize s
    let opened := depth + ts.count (.symbol "{")
    let closed := ts.count (.symbol "}")
    if opened == closed && opened > 0 then return ts
    return ts ++ (← enclosing tokenize (opened-closed) ss)

def chunk (lines : List String) (head : String) (tokenize := Scalar.Lexer.tokenize) : Option Tokens := do
  guard (lines.countP (·.startsWith head) == 1)
  enclosing tokenize 0 (lines.dropWhile (!·.startsWith head))

def definition (lines : List String) (head args : String) (tokenize := Scalar.Lexer.tokenize) : Option Tokens := do
  let head := head ++ "("
  let tokens ← chunk lines head tokenize
  Scalar.Header.consume (head ++ args ++ ") {") tokens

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
