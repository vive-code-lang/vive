-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.LocalNames
import Vive.Surface.Frame.Family.Prepared
import Vive.Surface.Frame.Logical.Calls

/-! A visible statement fragment can occupy a whole logical call row.
    The header pass supplies ordinary names before any implicit calls
    are selected. Each selected row carries that scope into nested
    expansions. -/
namespace Vive.Surface.Frame.FamilyFragment.Direct

abbrev Permit := String → Bool
abbrev Sites := Std.HashMap Nat Permit

def visible (scope : TemplateScope) (name : String) :=
  (scope.lookup? name).any (fun f => f.statements && !f.assembly)

/-- Fast test before retaining the prepared declaration rows. -/
def head? (row : Substring) : Option String := do
  guard row.front.isWhitespace
  let text := row.trimLeft
  let word := text.takeWhile Source.Bodies.namePart
  let gap := text.dropWhile Source.Bodies.namePart
  guard (!word.isEmpty && !word.front.isDigit && FamilyDirective.gap gap && !gap.trimLeft.isEmpty)
  return word.toString

def possible (scope : TemplateScope) (row : Substring) : Bool :=
  (head? row).any (visible scope)

def selected (scope : TemplateScope) (allow : Permit) (ts : Array Token) (i j : Nat) : Bool := Id.run do
  let head := ts[i]!
  unless visible scope head.text do return false
  if head.line != ts[j-1]!.line || Logical.Calls.reserved.contains head.text then return false
  if i+1 == j then return false
  if Logical.Calls.adjacent ts (i+1) || Logical.Calls.reservedHead ts i j then return false
  let arg := ts[i+1]!.text
  unless Logical.Calls.atom ts (i+1) && !["as","in","then","else","either","or","and"].contains arg do return false
  return allow head.text && !(ts.extract (i+1) j).any (fun t => ["=","=>",":=","->",";"].contains t.text)

/-- Local functions and indexed edits are introduced in a body. -/
def bound (ts : Array Token) : Std.HashSet String := Id.run do
  let mut names := {}
  for i in [:ts.size-1] do
    if ["let","edit"].contains ts[i]!.text then names := names.insert ts[i+1]!.text
  return names

def lines (scope : TemplateScope) (allow : Permit) (ts : Array Token)
    (rows : Array String) (offset : Nat) (out : Sites) : Sites := Id.run do
  let mut out := out
  let mut depth := 0
  for i in [:ts.size-1] do
    let first := ts[i]!
    if depth == 0 && (i == 0 || ts[i-1]!.line != first.line) then
      let j := Logical.Rows.stop ts i
      if first.text == "expand" || (selected scope allow ts i j &&
          possible scope rows[first.line-offset]!.toSubstring) then
        out := out.insert first.line allow
    if ["(","[","{"].contains first.text then depth := depth+1
    else if [")","]","}"].contains first.text then depth := depth-1
  return out

/-- A continuation inside parentheses belongs to its opening row.
    Token sites here index the pending rows before body placement. -/
def textSites (scope : TemplateScope) (allow : Permit) (rows : Array String)
    (offset : Nat) (out : Sites := {}) : Sites := Id.run do
  unless rows.any (fun r => FamilyDirective.invokes r.toSubstring || possible scope r.toSubstring) do return out
  let body := String.intercalate "\n" rows.toList
  let .ok ts := lexFrame "" body offset | return out
  let locals := bound ts
  return lines scope (fun name => allow name && !locals.contains name) ts rows offset out

/-- Only an indented logical function body receives a scope for direct
    fragment calls. Declaration rows and their providers are already bound. -/
def regions (p : FamilyPass.Prepared) (scope : String → Permit) (mask : Std.HashSet Nat) : Sites := Id.run do
  let mut start : Option Nat := none
  let mut qualifier := ""
  let mut selected := {}
  let add := fun qual a b out =>
    let allow := scope qual
    textSites p.families allow ((p.rows.extract a b).map (·.text)) (a+1) out
  for h : i in [:p.rows.size] do
    let row := p.rows[i].text.toSubstring
    if mask.contains (i+1) || !Source.Rows.topLevel row then continue
    if let some j := start then selected := add qualifier j i selected
    start := if Source.Bodies.functionHead row then some i else none
    if Source.Bodies.isNamespace row then qualifier := (Source.Bodies.namespacePrefix "" 0 row).toOption.getD ""
  if let some j := start then selected := add qualifier j p.rows.size selected
  return selected

/-- Each nested invocation belongs to one physical provider row. The
    enclosing scope selects that provider's literal names. -/
def nested (u : DeclarationFamily.Use) (allow : Permit) : Option (ExpandedRow → Option Permit) := do
  let f := u.family
  guard (!f.assembly)
  let hidden := u.privateKeys
  let permits := fun n => allow n && !hidden.contains n && !f.parameters.any (·.key == n)
  let selected := textSites u.scope permits f.body f.firstLine
  guard (!selected.isEmpty)
  return fun row => do
    guard (row.origin.file == some f.file)
    let i := row.origin.number
    let rule ← selected[i]?
    let raw ← f.body[i-f.firstLine]?
    let word := fun s : String => (s.toSubstring.trimLeft.takeWhile Source.Bodies.namePart).toString
    guard (word raw == word row.text)
    return rule

end Vive.Surface.Frame.FamilyFragment.Direct
