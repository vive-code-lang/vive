-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
import Vive.Surface.Frame.Family.StaticWord
import Vive.Surface.Frame.Operands

namespace Vive.Surface.Frame

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if name.contains '{' then Substitution.text name bindings else bindings.getD name name

private structure Scope where
  column : Nat
  selector : Nat
  body : Nat
  outer : Substitution.Bindings
  inner : Substitution.Bindings

private def selectorEnd (ts : Array Token) (start : Nat) :=
  match ts[start]?.map (·.text) with
  | some "[" => Template.bracketEnd ts start 0
  | some ".." => start + 2
  | _ => start + 1

/-- Only nested braced binders shadow interpolation. Their table is
    selected in the outer scope, which still supplies bare names. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  guard (ts[i]!.text == "static")
  let keyword ← ts[i+1]?
  if keyword.text == "let" then
    let (key,s) ← (Pass.finish StaticWord.binder {path := "",tokens := ts,pos := i+2}).toOption
    let brace := "{" ++ Family.unbraced key ++ "}"
    let inner := (outer.erase key).insert brace brace
    return ⟨ts[i]!.column-1,s.pos,StaticWord.lineEnd ts ts[i]!.line s.pos,outer,inner⟩
  guard (keyword.text == "for" || keyword.text == "expand")
  let (head,s) ← (Pass.finish (Family.binders true <* expect "in") {path := "", tokens := ts, pos := i+2}).toOption
  let names := head.names.filter (·.startsWith "{")
  guard (!names.isEmpty)
  let inner := names.foldl (fun env name => env.insert name name) outer
  return ⟨ts[i]!.column,s.pos,selectorEnd ts s.pos,outer,inner⟩

def rowEnvironments (ts : Array Token) (outer : Substitution.Bindings) : Array Substitution.Bindings := Id.run do
  if !ts.any (·.text == "static") then return #[]
  let mut stack : List Scope := []
  let mut scopes := #[]
  for i in [:ts.size] do
    let token := ts[i]!
    if i > 0 && token.line != ts[i-1]!.line then
      stack := stack.dropWhile fun s => i >= s.body && token.column <= s.column
    let env := match stack.head? with
      | none => outer
      | some s =>
        if i >= s.body then s.inner
        else if i >= s.selector then s.outer
        else if ts[i-1]!.text == "{" then {} else s.inner
    if let some s := nestedScope ts i env then stack := s :: stack
    scopes := scopes.push env
  return scopes

/-- Instantiate one row while translating columns into the containing
    scope. Token line numbers and constructor metadata stay intact. -/
def bindRow (names values : Array String) (removed : Nat) (template : Array Token) :=
  let bindings := Substitution.environment names values
  let scopes := rowEnvironments template bindings
  template.mapIdx fun i t =>
    {t with text := bindName (scopes[i]?.getD bindings) t.text,column := t.column-removed}

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {})
    (codes : Codes := {}) : Except String (Option Expansion) := do
  FamilyFragment.finish path (← FamilyPass.prepare path source imports codes)

end Vive.Surface.Frame
