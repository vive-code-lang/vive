-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Normalize
import Vive.Surface.Declarations.Headers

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
  [⟨o.site.token root,root,.fields o.fields,[]⟩]

structure Parameter where
  name : String
  ty : String
  mode : String := ""
  opening? : Option InputOpening := none
  defaultValue? : Option Int := none
  deriving Inhabited

def symbol : Parse String := do
  let t ← Surface.take
  unless Identifier.valid t.text (allowHyphen := true) do Surface.syntaxError t "expected a place name"
  return t.text

inductive HeaderPart where
  | places | inputs | results | suffix

def parameterMode : HeaderPart → Parse String
  | .places => pure ""
  | .results | .suffix => do discard <| Surface.accept "?"; return ""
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

/-- A role carries its input mode when both its type and mode come
    from the declaration. A written type supplies a fresh role. -/
def inputMode (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) :=
  if (part matches .inputs) && mode.isEmpty && ty.isNone && defaults.editInputs.contains n then "edit" else mode

def parameter (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) : Parse Parameter := do
  let some t := ty <|> defaults.lookup n | Surface.syntaxError (← Surface.peek) s!"missing type for '{n}'"
  return {name := n, ty := t, mode := inputMode part defaults mode ty n}

def openingFields : Parse (List String) := do
  if ← Surface.accept ".." then return []
  parameterNames [")"]

private def directFields : Parse (List Token) := do
  let mut fields := #[]
  while ← Surface.accept "." do
    fields := fields.push (← parseName)
  return fields.toList

def placeBinding : Parse PlaceBinding := do
  let all ← Surface.accept ".."
  let first ← parseName
  let explicit := !all && (← Surface.accept "=")
  let target ← if explicit then parseName else pure first
  let mut fields ← directFields
  let path := ".".intercalate (target.text :: fields.map Token.text)
  let mut items := #[]
  while ← Surface.accept "[" do
    let t ← Surface.peek
    let i ← if t.text.front.isDigit then do
        discard Surface.take
        pure {t with text := toString (← Surface.number t)}
      else parseName
    Surface.expect "]"
    fields ← directFields
    items := items.push (i,fields.map Token.text)
  let names : PlaceNames ← if all then pure (.fields [])
    else if explicit then pure (.alias first)
    else if ← Surface.accept "(" then do
      let names ← openingFields
      Surface.expect ")"
      pure (.fields names)
    else if let some n := fields.getLast? then pure (.alias n)
    else Surface.syntaxError target "expected a record field"
  return ⟨target,path,names,items.toList⟩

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

structure ItemBinder where
  item : Token
  fields : List PlaceBinding := []
  assign : Bool := false

def itemBinder : Parse ItemBinder := do
  if let some (item,fields) ← openingBefore? "in" then return {item,fields}
  let assign := (← Surface.peek).text == "set" && (← Surface.peekAt 1).text != "in"
  if assign then discard Surface.take
  return {item := ← parseName, assign}

/-- A selection inherits the named input's type when its annotation is
    absent. Named signatures have already been spliced. -/
def openedParameter (stop : List String) (mode : String) (defaults : PlaceTypes) : Parse Parameter := do
  let marker ← Surface.peek
  if mode == "out" then Surface.syntaxError marker "cannot open a vacant parameter"
  let (n, fields) ← openingTarget
  let p ← parameter .inputs {defaults with defaultType := none} mode (← annotation stop) n
  return {p with opening? := some ⟨marker.toSite, fields⟩}

def Parameter.acceptsDefault (p : Parameter) := p.mode.isEmpty || p.mode == "val"

/-- A signed literal after the last group can initialize that suffix.
    The first group is always required. A tuple expression after the
    equals sign is the ordinary inline body. -/
def resultInitializer (s : Cursor) :=
  (Direct.afterDefault? s.tokens s.pos).any (["<eof>","!","="].contains ·)

def readDefault (part : HeaderPart) (ps : List Parameter) : Parse (List Parameter) := do
  unless (part matches .inputs) || ((part matches .suffix) && resultInitializer (← get)) do return ps
  unless ← Surface.accept "=" do return ps
  let site ← Surface.peek
  let v ← Parser.signedNumber
  unless ps.all Parameter.acceptsDefault do
    Surface.syntaxError site s!"default {v} requires ordinary inputs"
  return ps.map fun p => {p with defaultValue? := some v}

def parameterGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  let mode ← parameterMode part
  if (part matches .inputs) && ((← Surface.peek).text == ".." || (← Surface.peekAt 1).text == "(") then
    return [← openedParameter stop mode defaults]
  let stop := if part matches .inputs then "=" :: stop else stop
  let names ← parameterNames stop
  let ty ← annotation stop
  readDefault part (← names.mapM (parameter part defaults mode ty))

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

def addDefaults (known : PlaceTypes) (xs : List Parameter) (named : Std.HashMap String String) (edit : Bool) : PlaceTypes :=
  if edit then
    {known with named, editInputs := xs.foldl (fun s p => s.insert p.name) known.editInputs}
  else {known with named}

def namedDefaults (known : PlaceTypes) (edit := false) : Parse PlaceTypes := do
  modify declarationGroups
  let xs ← parameters ["<eof>"] .places {}
  return addDefaults known xs (← xs.foldlM remember known.named) edit

def signatureDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "signature"
  let edit ← Surface.accept "edit"
  Surface.expect ":"
  namedDefaults known edit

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
