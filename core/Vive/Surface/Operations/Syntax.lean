-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Operations.Headers

namespace Vive.Surface.Operations
open Vive.Surface
namespace Reader
open Vive.Surface.Parser (parens collect)
open scoped Pass.Recursion

def nestedAction : Action → Bool
  | .call .. | .forward .. => true
  | .finish _ _ values => values.any (·.1.isSome)
  | _ => false

def terminal : Action → Bool
  | .call .. | .forward .. | .finish .. => true
  | _ => false

def returning (lexical : Bool) (site : Token) : Parse Action := do
  unless lexical do return .finish site none (← parens returnValue)
  if ["ok","err"].contains (← peek).text then
    let edge ← take
    let roles ← parens identifier
    return .finish site (some (edge.text == "ok")) (roles.map ((none,·)))
  return .forward (← reference) (← bindings)

def exchange (site : Token) : Parse Action := do
  expect "("; let buffer ← identifier; expect ","
  let (_,idx) ← word "S_BODY_WORD"
  if !(← accept ",") then parseError (← peek) "S_BODY_WORD" "exchange index must be a literal"
  let scalar ← identifier; expect ")"
  unless (← accept "else") && (← accept "{") && (← accept "}") do
    parseError site "S_BODY_POLICY" "exchange requires an explicit empty refusal block: else {}"
  return .exchange site buffer idx scalar

def call (lexical : Bool) (name : Token) (child : Parse (Array Action)) : Parse Action := do
  let args ← bindings
  let both ← if !lexical && (← peek).text == "both" then some <$> take else pure none
  let yes ← child
  let no ← if both.isNone then do
    unless ← accept "else" do parseError name (if lexical then "S_LEX_POLICY" else "S_BODY_POLICY") "a call requires both ordinary continuations"
    some <$> child
  else do
    if (← peek).text == "else" then parseError (← peek) "S_BODY_POLICY" "both already supplies each ordinary continuation"
    pure none
  return .call name args yes no both

def named (lexical : Bool) (locals : Std.HashSet String) (child : Parse (Array Action)) :
    Parse (Action × Std.HashSet String) := do
  let t ← peek
  if !validName t.text then parseError t (if lexical then "S_LEX_SCOPE" else "S_BODY_SCOPE") "expected an operation action"
  let n ← reference
  if (← peek).text == "(" then return (← call lexical n child,locals)
  if lexical || n.text.contains '.' || !(← accept ":=") then
    parseError n (if lexical then "S_LEX_SCOPE" else "S_BODY_SCOPE") "expected a literal binding or operation call"
  if locals.contains n.text then parseError n "S_DUPLICATE" "duplicate body-local binding"
  let (_,v) ← word "S_BODY_WORD"
  unless ← accept ";" do parseError (← peek) "S_BODY_WORD" "raw-word initializers cannot contain expressions"
  return (.localWord n v,locals.insert n.text)

def action (lexical : Bool) (locals : Std.HashSet String) (child : Parse (Array Action)) :
    Parse (Action × Std.HashSet String) := do
  let t ← peek
  if ← accept "return" then
    let value ← returning lexical t
    expect ";"
    return (value,locals)
  if !lexical && t.text == "drop" && (← peekAt 1).text == "(" then
    discard take; expect "("; let n ← identifier; expect ")"; expect ";"
    return (.drop t n,locals)
  if !lexical && t.text == "exchange" && (← peekAt 1).text == "(" then
    discard take
    return (← exchange t,locals)
  named lexical locals child

def actionStep (lexical : Bool) (child : Parse (Array Action)) (locals : Std.HashSet String) :
    Parse (Option Action × Std.HashSet String) := do
  let (val,seen) ← action lexical locals child
  if lexical && (← peek).text != "}" then parseError (← peek) "S_LEX_SCOPE" "calls and returns terminate their sequence"
  return (some val,seen)

def checkEnd (lexical nested : Bool) (actions : Array Action) (closing : Token) : Parse Unit := do
  if lexical && actions.isEmpty then parseError closing "S_LEX_SCOPE" "a body needs a terminal call or return"
  if !lexical && (nested || actions.any nestedAction) then
    let some i := actions.findIdx? terminal | parseError closing "S_BODY_SCOPE" "each continuation needs a terminal return or call"
    if let some next := actions[i+1]? then
      parseError next.site "S_BODY_SCOPE" "returns and nested calls terminate the sequence"

def sequence (lexical nested : Bool) (child : Parse (Array Action)) : Parse (Array Action) := do
  expect "{"
  let (actions,_) ← collect (·.text != "}") ∅ (actionStep lexical child)
  let closing ← take
  checkEnd lexical nested actions closing
  return actions

open Lean.Order in
@[partial_fixpoint_monotone] theorem sequence_mono {γ : Type} [PartialOrder γ] (lexical nested : Bool)
    (child : γ → Parse (Array Action)) (h : monotone child) :
    monotone (fun k => sequence lexical nested (child k)) := by
  unfold sequence actionStep action named call
  repeat' first | assumption | apply monotone_const | monotonicity

def body (lexical nested : Bool) : Parse (Array Action) :=
  sequence lexical nested (fun s => body lexical true s)
partial_fixpoint

def incomingList : Parse (Bool × Array Input) := do
  if (← peek).text == "(" then return (true,← inputs)
  return (false,#[])

abbrev Arms := Option (Array Action) × Option (Array Action)

def alternatives (lexical : Bool) (name target : Token) : Parse Arms := do
  let yes ← if (← peek).text == "{" then some <$> body lexical false else pure none
  let no ← if ← accept "else" then some <$> body lexical false else pure none
  if lexical && (yes.isNone || no.isNone) then parseError target "S_LEX_POLICY" "the initial operation requires both continuations"
  if yes.isNone && no.isNone then parseError name "S_BODY_SCOPE" "expected an operation continuation"
  return (yes,no)

def classification (lexical : Bool) (yes no : Option (Array Action)) : Form :=
  if lexical then .lexical
  else if yes.any (·.any nestedAction) || no.any (·.any nestedAction) then .tree
  else .branch

def declaration : Parse Syntax := do
  discard <| accept "pub"
  let name ← identifier
  let (lexical,extra) ← incomingList
  expect "="
  let target ← reference
  let lits ← literals lexical
  let (yes,no) ← alternatives lexical name target
  expect "<eof>"
  return ⟨name,target,lits,extra,yes,no,classification lexical yes no⟩

end Reader

def parse (path : String) (tokens : Array Token) : Except String Syntax := do
  let end_ := tokens.back!
  return (← Pass.finish Reader.declaration {path, tokens := tokens.push {end_ with text := "<eof>"}}).1

end Vive.Surface.Operations
