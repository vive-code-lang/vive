-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Syntax.Declarations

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

private def argumentList (item : Parse α) : Parse (Array α) := do
  expect "("
  let mut out := #[]
  unless ← accept ")" do
    out := out.push (← item)
    while ← accept "," do out := out.push (← item)
    expect ")"
  return out

private def distinctBy (xs : Array α) (name : α → Token) (message : String) : Parse Unit := do
  let mut seen : Std.HashSet String := {}
  for x in xs do
    let t := name x
    if seen.contains t.text then parseError t "S_DUPLICATE" message
    seen := seen.insert t.text

private def bindings : Parse (Array (Token × Token)) := do
  let args ← argumentList do
    let formal ← identifier; expect ":"; return (formal,← identifier)
  distinctBy args Prod.fst "duplicate explicit callee binding"
  return args

private def word (code : String) : Parse (Token × UInt64) := do
  let t ← take
  if !t.text.front.isDigit then parseError t code "expected an unsigned literal within 0..4294967295"
  let n ← number t
  if n > 4294967295 then parseError t code "operation literal exceeds the Surface numeric bound"
  return (t,n.toUInt64)

private def returnValues : Parse (Array (Option Token × Token)) :=
  argumentList do
    let n ← identifier
    if ← accept ":" then
      if (← peek).text.front.isDigit || (← peek).text == "-" then
        let (t,v) ← word "S_BODY_WORD"
        return (some n,{t with text := toString v.toNat})
      return (some n,← identifier)
    return (none,n)

private def nestedAction : Action → Bool
  | .call .. | .forward .. => true
  | .finish _ _ values => values.any (·.1.isSome)
  | _ => false

private def terminal : Action → Bool
  | .call .. | .forward .. | .finish .. => true
  | _ => false

private partial def block (lexical : Bool) (depth : Nat) : Parse (Array Action) := do
  if depth > 32 then parseError (← peek) "S_LIMIT" "nested call depth must not exceed 32"
  expect "{"
  let mut actions := #[]
  let mut locals : Std.HashSet String := {}
  while (← peek).text != "}" do
    let t ← peek
    if ← accept "return" then
      if lexical then
        if ["ok","err"].contains (← peek).text then
          let edge ← take
          let roles ← argumentList identifier
          actions := actions.push (.finish t (some (edge.text == "ok")) (roles.map ((none,·))))
        else actions := actions.push (.forward (← reference) (← bindings))
      else actions := actions.push (.finish t none (← returnValues))
      expect ";"
    else if !lexical && t.text == "drop" && (← peekAt 1).text == "(" then
      discard take; expect "("; let n ← identifier; expect ")"; expect ";"
      actions := actions.push (.drop t n)
    else if !lexical && t.text == "exchange" && (← peekAt 1).text == "(" then
      discard take; expect "("; let buffer ← identifier; expect ","
      let (_,idx) ← word "S_BODY_WORD"
      if !(← accept ",") then parseError (← peek) "S_BODY_WORD" "exchange index must be a literal"
      let scalar ← identifier; expect ")"
      unless (← accept "else") && (← accept "{") && (← accept "}") do
        parseError t "S_BODY_POLICY" "exchange requires an explicit empty refusal block: else {}"
      actions := actions.push (.exchange t buffer idx scalar)
    else
      if !validName t.text then parseError t (if lexical then "S_LEX_SCOPE" else "S_BODY_SCOPE") "expected an operation action"
      let n ← reference
      if (← peek).text == "(" then
        let args ← bindings
        let both ← if !lexical && (← peek).text == "both" then some <$> take else pure none
        let yes ← block lexical (depth+1)
        let no ← if both.isNone then do
          unless ← accept "else" do parseError n (if lexical then "S_LEX_POLICY" else "S_BODY_POLICY") "a call requires both ordinary continuations"
          some <$> block lexical (depth+1)
        else do
          if (← peek).text == "else" then parseError (← peek) "S_BODY_POLICY" "both already supplies each ordinary continuation"
          pure none
        actions := actions.push (.call n args yes no both)
      else
        if lexical || n.text.contains '.' || !(← accept ":=") then parseError n (if lexical then "S_LEX_SCOPE" else "S_BODY_SCOPE") "expected a literal binding or operation call"
        if locals.contains n.text then parseError n "S_DUPLICATE" "duplicate body-local binding"
        locals := locals.insert n.text
        let (_,v) ← word "S_BODY_WORD"
        unless ← accept ";" do parseError (← peek) "S_BODY_WORD" "raw-word initializers cannot contain expressions"
        actions := actions.push (.localWord n v)
    if lexical && (← peek).text != "}" then parseError (← peek) "S_LEX_SCOPE" "calls and returns terminate their sequence"
  let closing ← take
  if lexical && actions.isEmpty then parseError closing "S_LEX_SCOPE" "a body needs a terminal call or return"
  if !lexical && (depth > 0 || actions.any nestedAction) then
    for i in [1:actions.size] do
      if terminal actions[i-1]! then parseError actions[i]!.site "S_BODY_SCOPE" "returns and nested calls terminate the sequence"
    unless actions.back?.any terminal do parseError closing "S_BODY_SCOPE" "each continuation needs a terminal return or call"
  return actions

def parse (path : String) (tokens : Array Token) : Except String Syntax := do
  let end_ := tokens.back!
  let parser : Parse Syntax := do
    discard <| accept "pub"
    let name ← identifier
    let lexical := (← peek).text == "("
    let mut extra := #[]
    if lexical then
      extra ← argumentList do
        let n ← identifier; expect ":"; let selector ← reference
        let [op,formal] := selector.text.splitOn "." | parseError selector "S_LEX_INPUT" "select an incoming operation.formal"
        expect "("; let anchor ← identifier; expect ")"
        return ⟨n,op,formal,anchor⟩
      distinctBy extra Input.name "duplicate incoming role"
    expect "="
    let target ← reference
    let lits ← argumentList do
      let formal ← identifier; expect ":"
      let code := if lexical then "S_LEX_WORD" else "S_BODY_WORD"
      let v ← word code
      unless [",",")"].contains (← peek).text do parseError (← peek) code "provider bindings require a single literal"
      return (formal,v.2)
    distinctBy lits Prod.fst "duplicate initial literal"
    let yes ← if (← peek).text == "{" then some <$> block lexical 0 else pure none
    let no ← if ← accept "else" then some <$> block lexical 0 else pure none
    if lexical && (yes.isNone || no.isNone) then parseError target "S_LEX_POLICY" "the initial operation requires both continuations"
    if yes.isNone && no.isNone then parseError name "S_BODY_SCOPE" "expected an operation continuation"
    expect "<eof>"
    let form := if lexical then Form.lexical else if (yes.any (·.any nestedAction) || no.any (·.any nestedAction)) then .tree else .branch
    return ⟨name,target,lits,extra,yes,no,form⟩
  return (← Pass.finish parser {path, tokens := tokens.push {end_ with text := "<eof>"}}).1

end Vive.Surface.Operations
