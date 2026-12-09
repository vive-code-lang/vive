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

/-- A static parameter can supply the name or constructor of a
    callable. Reserve its possible names until static substitution. -/
def binding? (ts : Array Token) (params : List String) : Option Permit := Id.run do
  let dynamic := fun t : Token => t.text == "{" || params.contains t.text
  unless ts[0]!.text == "let" || dynamic ts[0]! do return none
  let target := ts[1]!.text
  let matchesName : Permit := if dynamic ts[1]! then fun _ => true
    else if ts[2]?.any (·.text == "{") then fun n => n.startsWith target
    else (· == target)
  if ts.any dynamic then return some matchesName
  for k in [2:ts.size-1] do
    if Logical.Layout.Line.functionBinding ts k then return some matchesName
  return none

structure Block where
  pad : Nat
  level : Nat
  params : List String

structure Scope where
  parents : List Block := []
  bindings : List (Nat × Permit) := []
  depth : Nat := 0

def depthAfter (d : Nat) (s : String) :=
  if ["(","[","{"].contains s then d+1 else if [")","]","}"].contains s then d-1 else d

def Scope.row (s : Scope) (text : String) : Scope := Id.run do
  let .ok ts := lexFrame "" text 0 | return s
  if ts.size < 2 then return s
  let depth := ts.foldl (fun d t => depthAfter d t.text) s.depth
  if s.depth > 0 then return {s with depth}
  let pad := FamilyBody.padding text
  let parents := s.parents.dropWhile (·.pad >= pad)
  let top := parents.head?.getD ⟨0,0,[]⟩
  let mut params := top.params
  if Logical.Calls.loopHead ts[0]! ts[1]? then
    for t in ts.extract 2 (Logical.Calls.afterBinderAt ts 0) do
      if Identifier.valid t.text then params := t.text::params
  -- Of the static directives, only `for` opens a lexical block.
  let splice := ts[0]!.text == "static" && ts[1]!.text != "for"
  let child := if splice then top.level else top.level+1
  let mut bindings := s.bindings.dropWhile (·.1 > top.level)
  if let some name := binding? ts top.params then bindings := (top.level,name)::bindings
  return ⟨⟨pad,child,params⟩::parents,bindings,depth⟩

def Scope.shadows (s : Scope) (name : String) :=
  s.bindings.any (·.2 name) || s.parents.head?.any (·.params.contains name)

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
    depth := depthAfter depth first.text
  return out

/-- A continuation inside parentheses belongs to its opening row.
    Token sites here index the pending rows before body placement. -/
def textSites (scope : TemplateScope) (allow : Permit) (rows : Array String)
    (offset : Nat) (out : Sites := {}) : Sites := Id.run do
  unless rows.any (fun r => FamilyDirective.invokes r.toSubstring || possible scope r.toSubstring) do return out
  let body := String.intercalate "\n" rows.toList
  let .ok ts := lexFrame "" body offset | return out
  return lines scope allow ts rows offset out

/-- Only an indented logical function body receives a scope for direct
    fragment calls. Declaration rows and their providers are already bound. -/
def regions (p : FamilyPass.Prepared) (scope : String → Permit) (mask : Std.HashSet Nat) (init : α)
    (accept : Nat → Array ExpandedRow → Sites → α → α) : α := Id.run do
  let mut start : Option Nat := none
  let mut qualifier := ""
  let mut selected := init
  let add := fun qual a b out =>
    let rows := p.rows.extract a b
    let sites := textSites p.families (scope qual) (rows.map (·.text)) (a+1)
    if sites.isEmpty then out else accept (a+1) rows sites out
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
