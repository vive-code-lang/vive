-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical.Normalize
import Vive.Surface.Frame.TypePolicy
import Vive.Surface.Declarations.Headers

/-! Place names, parameter groups and named frame states of logical
    signatures. The default table supplies omitted type annotations. -/
namespace Vive.Surface.Frame.Logical
open Parser (manyWhile commaList)

structure Parameter where
  name : String
  ty : String
  mode : String := ""
  opening? : Option PlaceBinding := none
  defaultValue? : Option Int := none
  deriving Inhabited

def symbol : Parse String := do
  let t ← Surface.take
  unless Identifier.valid t.text (allowHyphen := true) do Surface.syntaxError t "expected a place name"
  return t.text

inductive HeaderPart where
  | places | roles | inputs | results | suffix

def parameterMode : HeaderPart → Parse String
  | .places | .roles => pure ""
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

def annotation (stop : List String) : Parse (Option String) := do
  if ← Surface.accept ":" then return some (← typeWord ("," :: stop))
  return none

/-- A role carries its input mode when both its type and mode come
    from the declaration. A written type supplies a fresh role. -/
def inputMode (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) :=
  if (part matches .inputs) && mode.isEmpty && ty.isNone && defaults.editInputs.contains n then "edit" else mode

def inheritedOpening (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) :=
  if (part matches .inputs) && ty.isNone && mode != "out" then defaults.inputOpenings[n]? else none

def parameter (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) : Parse Parameter := do
  let some t := ty <|> defaults.lookup n | Surface.syntaxError (← Surface.peek) s!"missing type for '{n}'"
  let opening? := inheritedOpening part defaults mode ty n
  return {name := n, ty := t, mode := inputMode part defaults mode ty n, opening?}

def openingFields : Parse (List String) := do
  if ← Surface.accept ".." then return []
  parameterNames [")"]

def directFields : Parse (Array Token) :=
  manyWhile (·.text == ".") (Surface.take *> parseName)

def placeIndex : Parse Token := do
  let t ← Surface.peek
  if t.text.front.isDigit then
    discard Surface.take
    return {t with text := toString (← Surface.number t)}
  parseName

def indexedFields : Parse (Token × Array Token) := do
  discard Surface.take
  let i ← placeIndex
  Surface.expect "]"
  return (i, ← directFields)

def placeNames (target : Token) (all : Bool) (rename last : Option Token) : Parse PlaceNames := do
  if all then return .fields []
  if let some name := rename then return .alias name
  if ← Surface.accept "(" then
    let fields ← openingFields
    Surface.expect ")"
    return .fields fields
  if let some name := last then return .alias name
  Surface.syntaxError target "expected a record field"

/-- Both a signature and a local binding describe a path. Resolving
    any subscript, including whether the slot is occupied, waits until use. -/
def selection (target : Token) (all : Bool) (rename : Option Token) : Parse PlaceBinding := do
  let fields ← directFields
  let items ← manyWhile (·.text == "[") indexedFields
  let last := (items.back?.map Prod.snd).getD fields
  let names ← placeNames target all rename last.back?
  let path := ".".intercalate (target.text :: fields.toList.map Token.text)
  return ⟨target, path, names, items.toList.map fun (i,fs) => (i,fs.toList.map Token.text)⟩

def placeBinding : Parse PlaceBinding := do
  let all ← Surface.accept ".."
  let first ← parseName
  if !all && (← Surface.accept "=") then return ← selection (← parseName) false first
  selection first all none

def openingTarget : Parse (String × List String) := do
  if ← Surface.accept ".." then return (← symbol, [])
  let root ← symbol
  Surface.expect "("
  let fields ← openingFields
  Surface.expect ")"
  return (root, fields)

/-- A selected name can also start a call. Read the opening only
    when its binder is followed by the requested separator. -/
def openingBefore? (separator : Option String) : Parse (Option (Token × List PlaceBinding)) := do
  let marker ← Surface.peek
  unless marker.text == ".." || (← Surface.peekAt 1).text == "(" do return none
  let .ok (root,fields) cursor := openingTarget (← get) | return none
  unless separator.all (fun required => cursor.tokens[cursor.pos]?.any (·.text == required)) do return none
  set cursor
  return some (marker.toSite.token root, [⟨marker.toSite.token root,root,.fields fields,[]⟩])

inductive ItemMode where
  | fresh | assign | place
  deriving BEq, Inhabited

structure ItemBinder where
  item : Token
  fields : List PlaceBinding := []
  mode : ItemMode := .fresh

def itemBinder : Parse ItemBinder := do
  if let some (item,fields) ← openingBefore? none then return {item,fields}
  if (← Surface.peekAt 1).text != "in" then
    if ← Surface.accept "set" then return {item := ← parseName, mode := .assign}
    if ← Surface.accept "place" then
      if let some (item,fields) ← openingBefore? none then return {item,fields,mode := .place}
      return {item := ← parseName, mode := .place}
  return {item := ← parseName}

/-- An item mode introduces a group, like a mode in a parameter list. -/
def traversalItems : Parse (ItemBinder × Array ItemBinder) := do
  let first ← itemBinder
  if (← Surface.peek).text == "in" then return (first,#[])
  let items ← manyWhile (·.text != "in") itemBinder
  let mut mode := first.mode
  let mut rest := #[]
  for item in items do
    if item.mode != .fresh then mode := item.mode
    rest := rest.push {item with mode}
  return (first,rest)

private def collectionOperand (names : Std.HashSet String) : Parse Expr := do
  let marker ← Surface.peek
  let loan ← Surface.accept "&"
  let root ← parseName
  if names.contains root.text then
    Surface.syntaxError root "traversal needs distinct item and collection names"
  let source := (← directFields).foldl Expr.field (.name root)
  return if loan then .unary marker source else source

/-- A plural traversal pairs its item names with named collection paths
    in order. Each item's name is distinct from every collection root. -/
def traversalSources (first : ItemBinder) (rest : Array ItemBinder) :
    Parse (Expr × Array (ItemBinder × Expr)) := do
  let mut names := ({} : Std.HashSet String).insert first.item.text
  for item in rest do
    if names.contains item.item.text then Surface.syntaxError item.item "duplicate traversal item"
    names := names.insert item.item.text
  let source ← collectionOperand names
  let mut more := #[]
  for item in rest do
    more := more.push (item,← collectionOperand names)
  let end_ ← Surface.peek
  if end_.text == ".." then Surface.syntaxError end_ "numeric range needs a single binder"
  return (source,more)

/-- A selection inherits the named input's type when its annotation is
    absent. Named signatures have already been spliced. -/
def openedParameter (stop : List String) (part : HeaderPart) (mode : String) (defaults : PlaceTypes) : Parse Parameter := do
  let marker ← Surface.peek
  if mode == "out" then Surface.syntaxError marker "cannot open a vacant parameter"
  let all ← Surface.accept ".."
  let n ← symbol
  let binding ← selection (marker.toSite.token n) all none
  let p ← parameter part {defaults with defaultType := none} mode (← annotation stop) n
  return {p with opening? := some binding}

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

def namesGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (mode : String) : Parse (List Parameter) := do
  let stop := if part matches .inputs then "=" :: stop else stop
  let names ← parameterNames stop
  let ty ← annotation stop
  readDefault part (← names.mapM (parameter part defaults mode ty))

/-- A loan names one typed input role. Its selection stays with the
    owner, and the ordinary reference type supplies read permission. -/
def borrowedParameter (defaults : PlaceTypes) : Parse Parameter := do
  Surface.expect "&"
  let atName ← Surface.peek
  let n ← symbol
  let some ty := defaults.named[n]? | Surface.syntaxError atName s!"missing named type for borrowed input '{n}'"
  return {name := n, ty := "ref<" ++ ty ++ ">", opening? := defaults.inputOpenings[n]?}

def parameterGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  if (part matches .inputs) && (← Surface.peek).text == "&" then return [← borrowedParameter defaults]
  let mode ← parameterMode part
  if (part matches .inputs | .roles) && opensInput (← Surface.peek) (← Surface.peekAt 1) then
    return [← openedParameter stop part mode defaults]
  namesGroup stop part defaults mode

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
  let inputOpenings := xs.foldl (fun m p => match p.opening? with
    | some binding => m.insert p.name binding
    | none => m) known.inputOpenings
  let editInputs := if edit then xs.foldl (fun s p => s.insert p.name) known.editInputs else known.editInputs
  {known with named, editInputs, inputOpenings}

def namedDefaults (known : PlaceTypes) (part : HeaderPart) (edit := false) : Parse PlaceTypes := do
  modify declarationGroups
  let xs ← parameters ["<eof>"] part {}
  let named ← xs.foldlM remember known.named
  return if part matches .roles then addDefaults known xs named edit else {known with named}

def signatureDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "signature"
  let edit ← Surface.accept "edit"
  Surface.expect ":"
  namedDefaults known .roles edit

def placeDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "places"
  if ← Surface.accept ":" then
    let ty ← typeWord ["<eof>"]
    return {known with defaultType := some ty}
  namedDefaults known .places

def placeSettings (known : PlaceTypes) : Parse (PlaceTypes × Option Source.ArithmeticMode) := do
  if (← Surface.peek).text == "defaults" then
    let (ty,mode) ← typePolicy
    return ({known with defaultType := some ty}, some mode)
  return (← placeDefaults known, none)

def readPlaceSettings (path : String) (line : Nat) (text : String) (known : PlaceTypes) :
    Except String (PlaceTypes × Option Source.ArithmeticMode) := do
  return (← Pass.finish (placeSettings known) {path,tokens := ← lexFrame path text line}).1

def placeTypes (path : String) (line : Nat) (text : String) (known : PlaceTypes) : Except String PlaceTypes := do
  return (← readPlaceSettings path line text known).1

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
