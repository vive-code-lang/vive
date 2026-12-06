-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Normalize
import Vive.Surface.Syntax.Lists

/-! Place names, parameter groups and named frame states of logical
    signatures. The default table supplies omitted type annotations. -/
namespace Vive.Surface.Frame.Logical
open Parser (manyWhile commaList)

/-- A whole input names all direct fields. A selector names just the
    fields it lists, in source order. -/
structure InputOpening where
  site : Site
  fields : List String
  deriving Inhabited

def InputOpening.bindings (o : InputOpening) (root : String) : List PlaceBinding :=
  let target := o.site.token root
  if o.fields.isEmpty then [⟨target, root, none⟩] else
    o.fields.map fun field => ⟨target, root ++ "." ++ field, some (o.site.token field)⟩

structure Parameter where
  name : String
  ty : String
  mode : String := ""
  opening? : Option InputOpening := none
  deriving Inhabited

def symbol : Parse String := do
  let t ← Surface.take
  unless Identifier.valid t.text (allowHyphen := true) do Surface.syntaxError t "expected a place name"
  return t.text

inductive HeaderPart where
  | places | inputs | results

def parameterMode : HeaderPart → Parse String
  | .places => pure ""
  | .results => do discard <| Surface.accept "?"; return ""
  | .inputs => do
    if ← Surface.accept "?" then return "out"
    let next := (← Surface.peekAt 1).text
    if (Identifier.valid next || next == "..") && ["edit","take","val"].contains (← Surface.peek).text then
      return (← Surface.take).text
    return ""

def parameterNames (stop : List String) : Parse (List String) := do
  let first ← symbol
  let rest ← manyWhile (fun t => !(":" :: "," :: stop).contains t.text) symbol
  return first :: rest.toList

def typeWord (stop : List String) : Parse String :=
  TypeNames.expandNotation <$> parseWord stop

def annotation (stop : List String) : Parse (Option String) := do
  if ← Surface.accept ":" then return some (← typeWord ("," :: stop))
  return none

def parameter (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) : Parse Parameter := do
  let some t := ty <|> defaults.lookup n | Surface.syntaxError (← Surface.peek) s!"missing type for '{n}'"
  return {name := n, ty := t, mode}

def openingFields : Parse (List String) := do
  if ← Surface.accept ".." then return []
  parameterNames [")"]

def openingTarget : Parse (String × List String) := do
  if ← Surface.accept ".." then return (← symbol, [])
  let root ← symbol
  Surface.expect "("
  let fields ← openingFields
  Surface.expect ")"
  return (root, fields)

/-- A selected name can also start a call. Read the opening only
    when its binder is followed by the requested separator. -/
def openingBefore? (separator : String) : Parse (Option (Token × List PlaceBinding)) := do
  let marker ← Surface.peek
  unless marker.text == ".." || (← Surface.peekAt 1).text == "(" do return none
  let .ok (root,fields) cursor := openingTarget (← get) | return none
  unless cursor.tokens[cursor.pos]?.any (·.text == separator) do return none
  set cursor
  return some (marker.toSite.token root, (InputOpening.mk marker.toSite fields).bindings root)

def itemBinder : Parse (Token × List PlaceBinding) := do
  if let some item ← openingBefore? "in" then return item
  return (← parseName, [])

/-- A selection inherits the named input's type when its annotation is
    absent. A bare prefix `..Name` still denotes a signature splice. -/
def openedParameter (stop : List String) (mode : String) (defaults : PlaceTypes) : Parse Parameter := do
  let marker ← Surface.peek
  if mode == "out" then Surface.syntaxError marker "cannot open a vacant parameter"
  let (n, fields) ← openingTarget
  let roles := if marker.text == ".." then {} else defaults.named
  let p ← parameter {named := roles} mode (← annotation stop) n
  return {p with opening? := some ⟨marker.toSite, fields⟩}

def parameterGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  let mode ← parameterMode part
  if (part matches .inputs) && ((← Surface.peek).text == ".." || (← Surface.peekAt 1).text == "(") then
    return [← openedParameter stop mode defaults]
  let names ← parameterNames stop
  let ty ← annotation stop
  names.mapM (parameter defaults mode ty)

open scoped Pass.Recursion in
def parameters (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  let mut fields := #[]
  while !stop.contains (← Surface.peek).text do
    fields := fields ++ (← parameterGroup stop part defaults).toArray
    unless ← Surface.accept "," do break
  return fields.toList

def remember (types : Std.HashMap String String) (x : Parameter) : Parse (Std.HashMap String String) := do
  if types.contains x.name then Surface.syntaxError (← Surface.peek) s!"duplicate place type for '{x.name}'"
  return types.insert x.name x.ty

def namedDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  modify declarationGroups
  let xs ← parameters ["<eof>"] .places {}
  return {known with named := ← xs.foldlM remember known.named}

def signatureDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "signature"
  Surface.expect ":"
  namedDefaults known

def placeDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "places"
  if ← Surface.accept ":" then
    let ty ← typeWord ["<eof>"]
    return {known with defaultType := some ty}
  namedDefaults known

def placeTypes (path : String) (line : Nat) (text : String) (known : PlaceTypes) : Except String PlaceTypes := do
  return (← Pass.finish (placeDefaults known) {path,tokens := ← lexFrame path text line}).1

def frameState : Parse String := do
  Surface.expect "%"
  let n ← symbol
  let state ← if ← Surface.accept "." then pure ("." ++ (← symbol)) else pure ""
  return "%" ++ n ++ state

/-- A named frame carries its branded places together. Each omitted exit
    preserves the input state. Core expands states in the defining module. -/
def frameStates : Parse (List String) := do
  return (← commaList frameState).toList

end Vive.Surface.Frame.Logical
