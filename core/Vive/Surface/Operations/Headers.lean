-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Syntax.Lists

namespace Vive.Surface.Operations
open Vive.Surface

/-- An operation call consumes the checked entry and chooses one of two ordinary exits.
    A missing refusal body on a nested `both` call shares the successful continuation. -/
inductive Action where
  | localWord (name : Token) (value : UInt64)
  | drop (site role : Token)
  | exchange (site buffer : Token) (index : UInt64) (word : Token)
  | finish (site : Token) (outcome : Option Bool) (roles : Array (Option Token × Token))
  | call (target : Token) (args : Array (Token × Token)) (ok : Array Action)
         (err : Option (Array Action)) (both : Option Token)
  | forward (target : Token) (args : Array (Token × Token))
  deriving Repr, Inhabited

def Action.site : Action → Token
  | .localWord t _ | .drop t _ | .exchange t .. | .finish t .. | .call t .. | .forward t _ => t

inductive Form where | literal | branch | tree | lexical deriving BEq, Repr, Inhabited

def Form.profile : Form → String
  | .literal => "private-operation-forwarding"
  | .branch => "private-operation-continuation"
  | .tree => "private-nested-operation-continuation"
  | .lexical => "private-lexical-operation-continuation"

structure Input where
  name : Token
  operation : String
  formal : String
  anchor : Token
  deriving Repr, Inhabited

structure Syntax where
  name : Token
  target : Token
  literals : Array (Token × UInt64)
  extra : Array Input := #[]
  ok : Option (Array Action) := none
  err : Option (Array Action) := none
  form : Form
  deriving Repr, Inhabited

namespace Reader
open Vive.Surface.Parser (parens claimBy)

@[specialize] def arguments (item : Parse α) (name : α → Token) (message : String) : Parse (Array α) := do
  let xs ← parens item
  discard <| claimBy ∅ xs name fun _ => message
  return xs

def roleBinding : Parse (Token × Token) := do
  let formal ← identifier
  expect ":"
  return (formal,← identifier)

def bindings : Parse (Array (Token × Token)) :=
  arguments roleBinding Prod.fst "duplicate explicit callee binding"

def word (code : String) : Parse (Token × UInt64) := do
  let t ← take
  if !t.text.front.isDigit then parseError t code "expected an unsigned literal within 0..4294967295"
  let n ← number t
  if n > 4294967295 then parseError t code "operation literal exceeds the Surface numeric bound"
  return (t,n.toUInt64)

def returnValue : Parse (Option Token × Token) := do
  let n ← identifier
  unless ← accept ":" do return (none,n)
  if (← peek).text.front.isDigit || (← peek).text == "-" then
    let (t,v) ← word "S_BODY_WORD"
    return (some n,{t with text := toString v.toNat})
  return (some n,← identifier)

def incoming : Parse Input := do
  let n ← identifier
  expect ":"
  let selector ← reference
  let [op,formal] := selector.text.splitOn "." | parseError selector "S_LEX_INPUT" "select an incoming operation.formal"
  expect "("; let anchor ← identifier; expect ")"
  return ⟨n,op,formal,anchor⟩

def inputs : Parse (Array Input) :=
  arguments incoming Input.name "duplicate incoming role"

def literal (lexical : Bool) : Parse (Token × UInt64) := do
  let formal ← identifier
  expect ":"
  let code := if lexical then "S_LEX_WORD" else "S_BODY_WORD"
  let v ← word code
  unless [",",")"].contains (← peek).text do parseError (← peek) code "provider bindings require a single literal"
  return (formal,v.2)

def literals (lexical : Bool) : Parse (Array (Token × UInt64)) :=
  arguments (literal lexical) Prod.fst "duplicate initial literal"

end Reader
end Vive.Surface.Operations
