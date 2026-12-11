-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Binding

/-! Expand inline static selectors into ordered operands and retain the
    collection names used by block and inline selectors. -/
namespace Vive.Surface.Frame.Logical.Static

structure Expanded where
  tokens : Array Token
  queries : Std.HashSet String := {}

def Expanded.merge (w : Expanded) (seen : Std.HashSet String) :=
  {w with queries := w.queries.insertMany seen}

/-- Retain name selections made by an initializer or a test even
    when none of its tokens survive expansion. -/
def observations (codes : Codes) (ts : Array Token) (i first : Nat) : Std.HashSet String :=
  if codes.observe?.isNone then {} else
  let expression := fun start => CodeScope.queries codes [] (selectOperands (ts.extract start first)) {}
  match FamilyDirective.operation ts i with
  | "if" => expression (i+2)
  | "let" => expression (FamilyDirective.bindingHead ts i).1
  | "else" => {}
  | _ =>
    let selector := ts.extract (i+2) first
    if selector.any (·.text == "..") then CodeScope.queries codes [] (selectOperands selector) {}
    else codes.observe ts[first-1]!.text {}

namespace Elements

/-- Each row supplies one parenthesized expression. Its nested readers
    and refusals belong to the same ordinary operand as a written item. -/
def append (site : Site) (out item : Array Token) : Array Token :=
  let next := if out.isEmpty then out else out.push (site.token ",")
  ((next.push (site.token "(")) ++ item).push (site.token ")")

def emit (site : Site) (f : Family) (body : Array Token) : Array Token :=
  let template := rowTemplate body
  f.rows.foldl (fun out row => append site out (bindRow f.names row 0 template)) #[]

def read (tables : Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (close : String) : Except String (Family × Nat × Nat) := do
  let (f,c) ← Pass.finish (familyHeader (some tables)) {path,tokens:=ts,pos:=i}
  let site := ts[i]!.toSite
  let arrow := ts[c.pos]!
  unless arrow.text == "=>" && arrow.line == site.line do
    failAt path site "S_SYNTAX" "expected => after static element selection"
  let first := c.pos+1
  let some stop := elementEnd? ts site.line first [close] |
    failAt path site "S_SYNTAX" s!"expected {close} on the static element line"
  unless first < stop do failAt path site "S_SYNTAX" "expected a static element expression"
  return (f,first,stop)

def walk (tables : Family.Scope) (path : String) (ts : Array Token) (i : Nat)
    (acc : Expanded) : Except String Expanded := do
  if live : i+1 < ts.size then
    match elementClose? ts i with
    | none => walk tables path ts (i+1) {acc with tokens := acc.tokens.push ts[i]}
    | some close =>
      let (f,first,stop) ← read tables path ts i close
      let cells := emit ts[i].toSite f (ts.extract first stop)
      let queries := observations tables.codes ts i (first-1)
      walk tables path ts (max (i+1) stop) (({acc with tokens := acc.tokens ++ cells} : Expanded).merge queries)
  else return acc
termination_by ts.size-i
decreasing_by all_goals omega

/-- Read a surviving logical row before its enclosing static bindings
    go out of scope. The marker belongs only to the operand reader. -/
def row (tables : Family.Scope) (path : String) (ts : Array Token) : Except String Expanded :=
  if ts.any (·.text == "static") then
    walk tables path (ts.push (ts.back!.toSite.token "<eof>")) 0 {tokens := #[]}
  else .ok {tokens := ts}

end Elements
end Vive.Surface.Frame.Logical.Static
