-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Fragment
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

private def selectorEnd (ts : Array Token) (start : Nat) := Id.run do
  if ts[start]?.map (·.text) != some "[" then return start + 1
  let mut depth := 0
  for i in [start:ts.size] do
    if ts[i]!.text == "[" then depth := depth + 1
    if ts[i]!.text == "]" then
      depth := depth - 1
      if depth == 0 then return i + 1
  return ts.size

/-- Only nested braced binders shadow interpolation. Their table is
    selected in the outer scope, which still supplies bare names. -/
private def nestedScope (ts : Array Token) (i : Nat) (outer : Substitution.Bindings) : Option Scope := do
  guard (ts[i]!.text == "static" && ts[i+1]?.any fun t => t.text == "for" || t.text == "expand")
  let binders := do
    let tuple ← accept "("
    let names ← Family.parameters tuple (joined := true) (selection := true)
    expect "in"
    return names.filter (·.startsWith "{")
  let (names,s) ← (Pass.finish binders {path := "", tokens := ts, pos := i+2}).toOption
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
