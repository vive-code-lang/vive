-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CodeColumns

/-! A static family binds one symbol or a tuple. Literal rows
    contribute one value per parameter. A named code family
    contributes its member names and optionally their attributes in source order. -/
namespace Vive.Surface.Frame
open scoped Pass.Recursion

structure Family where
  names : Array String
  rows : Array (Array String)

namespace Family

/-- An indexed place is substituted as written. Each use resolves the
    index in its own expression context. -/
def indices (stem : String) : Parse String := do
  let mut path := stem
  while ← accept "[" do
    let i ← take
    unless Identifier.valid i.text do discard (number i)
    expect "]"
    path ← referenceFields (path ++ "[" ++ i.text ++ "]")
  return path

def qualified (symbol : String) : Parse String := do
  if ← accept ":" then
    expect ":"
    let member ← take
    unless member.text == "*" || Identifier.valid member.text do
      syntaxError member "expected a code member name or '*'"
    return symbol ++ "::" ++ member.text
  indices symbol

def value : Parse String := do
  let t ← take
  if t.text.startsWith "\"" then
    if let .error e := Core.ByteLiterals.decode t.text then syntaxError t e
    return t.text
  if Identifier.valid t.text then
    qualified (← referenceFields t.text)
  else if t.text.front.isDigit || (Codes.qualified? t.text).isSome then
    -- An enclosing static row may forward an already qualified code.
    return t.text
  else syntaxError t "expected a symbol, integer, or byte literal"

def series (item : Parse α) (more : Parse Bool) : Parse (Array α) := do
  let mut out := #[]
  repeat
    out := out.push (← item)
    unless ← more do break
  return out

def parameters (tuple : Bool) : Parse (Array String) := do
  let between := if tuple then accept "," else pure false
  let names ← series (do return (← identifier).text) between
  if tuple then expect ")"
  unless Vive.allDistinct names.toList do syntaxError (← peek) "duplicate family parameter"
  return names

def cells : Nat → Array String → Parse (Array String)
  | 0, out => pure out
  | n+1, out => do
    unless out.isEmpty do expect ","
    cells n (out.push (← value))

def row (tuple : Bool) (arity : Nat) : Parse (Array String) := do
  if tuple then expect "("
  let out ← cells arity #[]
  if tuple then expect ")"
  return out

def separator (multiline : Bool) : Parse Bool := do
  if ← accept "]" then return false
  let comma ← peek
  expect ","
  if multiline && (← peek).line > comma.line then
    if ← accept "]" then return false
  return true

def literal (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  let opening ← peek
  expect "["
  if ← accept "]" then return #[]
  let first ← peek
  series (row tuple arity) (separator (first.line > opening.line))

def table (scope : Option Codes) (tuple : Bool) (arity : Nat) : Parse (Array (Array String)) := do
  if let some codes := scope then
    unless (← peek).text == "[" do
      let group ← identifier
      let some rows := codes.group? group.text
        | syntaxError group s!"unknown code family '{group.text}'"
      if tuple then
        match CodeColumns.bindings codes rows arity with
        | .ok entries => return entries
        | .error msg => syntaxError group msg
      return rows.members.map fun (name,_) => #[name]
  literal tuple arity

end Family

def familyHeader (scope : Option Codes) : Parse Family := do
  expect "static"
  expect "for"
  let tuple ← accept "("
  let names ← Family.parameters tuple
  expect "in"
  let rows ← Family.table scope tuple names.size
  return ⟨names,rows⟩

end Vive.Surface.Frame
