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
  | _ => (Family.Range.dots? ts start).elim (start+1) fun dots => Family.Range.next ts (dots+1)

/-- An explicit brace binding has priority over the fallback to
    a bare name. Constants and loop parameters share this rule. -/
private def overlaps (env : Substitution.Bindings) (key : String) :=
  env.contains key || key.startsWith "{" && env.contains (Family.unbraced key)

private def shadow (env : Substitution.Bindings) (name : String) :=
  if name.startsWith "{" then env.insert name name else env.erase name

/-- The selector reads the outer row. Only binders that overlap with
    that row need a scope during this substitution. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  guard (ts[i]!.text == "static" && !outer.isEmpty)
  let keyword ← ts[i+1]?
  if FamilyDirective.operation ts i == "let" then
    let (key,s) ← (StaticWord.binder "" ts i).toOption
    guard (overlaps outer key)
    return ⟨ts[i]!.column-1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,shadow outer key,none⟩
  guard (keyword.text == "for" || keyword.text == "expand")
  let (head,s) ← (Pass.finish (Family.binders true <* expect "in") {path := "", tokens := ts, pos := i+2}).toOption
  let names := head.names.filter (overlaps outer)
  guard (!names.isEmpty)
  let inner := names.foldl shadow outer
  let stop := (elementClose? ts i).bind fun close => elementEnd? ts ts[i]!.line s.pos [close]
  return ⟨ts[i]!.column,s.pos,selectorEnd ts s.pos,outer,inner,stop⟩

private def firstScope? (ts : Array Token) (env : Substitution.Bindings) : Option (Nat × Scope) := Id.run do
  if env.isEmpty then return none
  for h : i in [:ts.size] do
    if ts[i].text == "static" then
      if let some s := nestedScope ts i env then return some (i,s)
  return none

/-- Until a nested name overlaps the row, every token reads `outer`.
    Materialize per-token environments only for rows that need them. -/
def rowEnvironments (ts : Array Token) (outer : Substitution.Bindings) : Array Substitution.Bindings := Id.run do
  let some (first,nested) := firstScope? ts outer | return #[]
  let mut stack := [nested]
  let mut scopes := Array.replicate (first+1) outer
  for i in [first+1:ts.size] do
    let token := ts[i]!
    if token.line != ts[i-1]!.line then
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

/-- A logical code qualifier can be two colon tokens or one deferred
    relative selector. A range delimiter is a single `..` token. -/
def memberSite (ts : Array Token) (i : Nat) :=
  i > 0 && match ts[i-1]!.text with
    | "." | "::" => true
    | ":" => i > 1 && ts[i-2]!.text == ":"
    | _ => false

/-- Bare member positions accept symbolic aliases. Explicit interpolation
    also admits numeric bindings inside a generated spelling. -/
def bindAt (env : Substitution.Bindings) (ts : Array Token) (i : Nat) (name : String) :=
  if memberSite ts i && !name.contains '{' then (memberBinding? env name).getD name
  else bindName env name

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
    | _ => {t with column,text := bindAt env template i t.text}

end Vive.Surface.Frame
