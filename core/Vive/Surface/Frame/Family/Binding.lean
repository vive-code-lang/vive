-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Substitution

/-! Substitute one static row into a token sequence. A nested binder can
    shadow its enclosing name while its selector still sees that name. -/
namespace Vive.Surface.Frame

/-- Most selectors are written inline. Build the inherited environment
    only when a nested selector reads symbolic cells from a table. -/
def Family.Scope.withRow (tables : Family.Scope) (names values : Array String) : Family.Scope :=
  {tables with rowBindings := Thunk.mk fun _ => tables.rowBindings.get.insertMany (Substitution.columns names values)}

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if !name.contains '{' then bindings.getD name name
  else if privateName name then
    -- Keep the private prefix out of the source scanner, which reads backticks as quotes.
    let base := name.takeWhile (· != '{')
    base ++ Substitution.text (name.drop base.length) bindings
  else Substitution.text name bindings

/-- A finite initializer, positional constructor or call can select
    its entire operand list. A subscript is still an ordinary expression. -/
def elementClose? (ts : Array Token) (i : Nat) : Option String := do
  guard (i > 0 && ts[i]!.text == "static" && ts[i+1]?.any (·.text == "for"))
  let opening := ts[i-1]!
  if opening.text == "[" then
    guard (i == 1 || ts[i-2]!.line != opening.line ||
      ["=",":=","=>","return","fail","then","else","(","[",",",":"].contains ts[i-2]!.text)
    return "]"
  guard (opening.text == "(" && i ≥ 2)
  let head := ts[i-2]!.text
  guard (head == "." || Template.adjacent ts (i-2) && (Identifier.valid head || privateName head || head == ">"))
  return ")"

private structure Scope where
  column : Nat
  selector : Nat
  body : Nat
  outer : Substitution.Bindings
  inner : Substitution.Bindings
  end? : Option Nat

private def selectorEnd (ts : Array Token) (start : Nat) :=
  match ts[start]?.map (·.text) with
  | some "[" => Template.bracketEnd ts start 0
  | some ".." => start + 2
  | _ => if ts[start+1]?.any (Family.explicitRange ts[start]!) then start + 3 else start + 1

/-- A bare loop binder hides the old bare name. A braced binder hides
    interpolation while leaving the bare name visible. -/
private def shadow (env : Substitution.Bindings) (name : String) :=
  if name.startsWith "{" then env.insert name name else env.erase name

/-- The selector reads the outer row. Only binders that overlap with
    that row need a scope during this substitution. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  guard (ts[i]!.text == "static" && !outer.isEmpty)
  let keyword ← ts[i+1]?
  if FamilyDirective.operation ts i == "let" then
    let (key,s) ← (StaticWord.binder "" ts i).toOption
    let bare := Family.unbraced key
    let brace := "{" ++ bare ++ "}"
    guard (outer.contains bare || outer.contains brace)
    let inner := (outer.erase key).insert brace brace
    return ⟨ts[i]!.column-1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,inner,none⟩
  guard (keyword.text == "for" || keyword.text == "expand")
  let (head,s) ← (Pass.finish (Family.binders true <* expect "in") {path := "", tokens := ts, pos := i+2}).toOption
  let names := head.names.filter fun key =>
    outer.contains key || key.startsWith "{" && outer.contains (Family.unbraced key)
  guard (!names.isEmpty)
  let inner := names.foldl shadow outer
  let stop := (elementClose? ts i).bind fun close => elementEnd? ts ts[i]!.line s.pos [close]
  return ⟨ts[i]!.column,s.pos,selectorEnd ts s.pos,outer,inner,stop⟩

def rowEnvironments (ts : Array Token) (outer : Substitution.Bindings) : Array Substitution.Bindings := Id.run do
  if !ts.any (·.text == "static") then return #[]
  let mut stack : List Scope := []
  let mut scopes := #[]
  for i in [:ts.size] do
    let token := ts[i]!
    if i > 0 && token.line != ts[i-1]!.line then
      stack := stack.dropWhile fun s => i >= s.body && token.column <= s.column
    if stack.head?.any (fun s => s.end? == some i) then stack := stack.tail
    let env := match stack.head? with
      | none => outer
      | some s =>
        if i >= s.body then s.inner
        else if i >= s.selector then s.outer
        else if ts[i-1]!.text == "{" then {} else s.inner
    if let some s := nestedScope ts i env then stack := s :: stack
    scopes := scopes.push env
  return scopes

/-- A bare member of a fragment can also be the name of a static
    binder. Its inaccessible identity alone may bind the member. -/
def privateMember (t : Token) := t.role matches .member _

/-- A logical code qualifier can be two colon tokens or one deferred
    relative selector. A range delimiter is a single `..` token. -/
def memberSite (ts : Array Token) (i : Nat) :=
  i > 0 && match ts[i-1]!.text with
    | "." | "::" => true
    | ":" => i > 1 && ts[i-2]!.text == ":"
    | _ => false

/-- A symbolic row cell may supply a bare member. Forwarded places
    start with their root, which can be a private fragment name. -/
def memberSpelling (value : String) :=
  Lexer.letter (Lexer.byteAt value 0) || privateName value || value == "*"

def memberBinding? (env : Substitution.Bindings) (key : String) :=
  env[key]?.filter memberSpelling

/-- Instantiate one row while translating columns into the containing
    scope. A binder consumes its matching private member tag. -/
def bindRow (names values : Array String) (removed : Nat) (template : Array Token) :=
  let bindings := Substitution.environment names values
  let scopes := rowEnvironments template bindings
  template.mapIdx fun i t =>
    let env := scopes[i]?.getD bindings
    let column := t.column-removed
    match t.role with
    | .member key =>
      match memberBinding? env key with
      | none => {t with column}
      | some text => {t with column,text,role := .ordinary}
    | _ =>
      let text := if memberSite template i && !t.text.contains '{' then
          (memberBinding? env t.text).getD t.text
        else bindName env t.text
      {t with column,text}

/-- A selected place is still one cell during nested row binding. Once
    expansion finishes, restore its selector delimiters for expression
    parsing. The cell grammar allows names and integers inside indices. -/
private def selectorWords (text : String) : List String :=
  let name := fun c => c != '[' && c != ']' && c != '.' && c != ':'
  (text.toList.splitBy fun a b => name a && name b).map String.mk

/-- Each part carries the position of the substituted name. Give the
    last part its width to preserve adjacency to the next token. -/
def selectorParts (t : Token) : List Token :=
  if Family.pathCell t.text '[' then
    let words := selectorWords t.text
    let count := words.length
    words.mapIdx fun i text => {t with text, width := if i+1 == count then t.width else 0}
  else if privateMember t then [{t with role := .ordinary}]
  else [t]

def selectPaths (ts : Array Token) : Array Token :=
  if ts.any (fun t => privateMember t || Family.pathCell t.text '[') then
    match ts.back? with
    | none => ts
    | some marker => (ts.pop.toList.flatMap selectorParts).toArray.push marker
  else ts

end Vive.Surface.Frame
