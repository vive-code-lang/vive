-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameMarkers
import Vive.Surface.Frame.Logical.Normalize
import Vive.Surface.Frame.Logical.Layout.Line
import Vive.Surface.Syntax.Lists

/-! Place names, parameter groups and named frame states of logical
    signatures. The default table supplies omitted type annotations. -/
namespace Vive.Surface.Frame.Logical
open Parser (manyWhile commaList)

abbrev placeToken := bindingName false

def symbol : Parse String := do return (← placeToken).text

abbrev PlaceTable := Std.HashMap String Parameter

def PlaceTable.member? (known : PlaceTable) (path : List String) : Option String :=
  let name := Parameter.slotName path
  if known[name]?.any (·.inputPath == path) then some name else none

inductive HeaderPart where
  | places | roles | inputs
  | results (known : PlaceTable)
  | suffix (known : PlaceTable)

/-- Only an exit inherits a place introduced by the current input list. -/
def HeaderPart.declaredType? (part : HeaderPart) (name : String) : Option String :=
  match part with
  | .results known | .suffix known => known[name]?.map Parameter.ty
  | _ => none

def parameterModifier (lead next : Token) (template := false) :=
  ["edit","take","val","view","read"].contains lead.text &&
    (Identifier.valid (symbolText next.operandName) true || template && next.text.contains '{')

def parameterMode : HeaderPart → Parse String
  | .places | .roles | .results _ | .suffix _ => pure ""
  | .inputs => do
    let lead ← Surface.peek
    if parameterModifier lead (← Surface.peekAt 1) then
      if lead.text == "read" then
        Surface.syntaxError lead "use 'view' for read-only access or `read` to name the input"
      return (← Surface.take).text
    return ""

def slotMode (role : String) (readOnly : Bool) : Source.SlotMode :=
  if readOnly then .read
  else if role == "val" then .value else if role == "edit" then .edit else .place

@[specialize] def parameterNamesWith (stop : List String) (read : Parse α) : Parse (List α) := do
  let first ← read
  let rest ← manyWhile (fun t => !(":" :: "," :: stop).contains t.text) read
  return first :: rest.toList

def memberPath : Parse (List String) := do
  let root ← symbol
  let fields ← manyWhile (·.text == ".") (Surface.take *> symbol)
  return root :: fields.toList

def exitName (known : PlaceTable) : Parse String := do
  if (← Surface.peekAt 1).text != "." then return ← symbol
  let t ← Surface.peek
  let path ← memberPath
  let some name := known.member? path |
    Surface.syntaxError t s!"unknown input group member '{String.intercalate "." path}'"
  return name

def fieldName : HeaderPart → Parse String
  | .results known | .suffix known => exitName known
  | _ => symbol

def parameterNames (stop : List String) (part : HeaderPart) :=
  parameterNamesWith stop (fieldName part)

/-- Each entry slot has its own occupancy, even when it shares a type. -/
def namedSlot (part : HeaderPart) (mode : String) : Parse (String × String) := do
  let name ← fieldName part
  if part matches .inputs then
    let marker ← Surface.peek
    if marker.text == "?" then
      unless mode.isEmpty do Surface.syntaxError marker s!"{mode} input '{name}' must be live"
      discard Surface.take
      return (name,"out")
  return (name,mode)

@[inline] def annotation (stop : List String) (physical := false) : Parse (Option String) := do
  if ← Surface.accept ":" then return some (← typeWord ("," :: stop) physical)
  return none

/-- A role carries its input mode when both its type and mode come
    from the declaration. A written type supplies a fresh role. -/
def inputMode (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) :=
  if mode == "view" then ""
  else if (part matches .inputs) && mode.isEmpty && ty.isNone && defaults.editInputs.contains n then "edit" else mode

def inheritedOpening (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) :=
  if (part matches .inputs) && ty.isNone && mode != "out" then defaults.inputOpenings[n]? else none

def parameter (part : HeaderPart) (defaults : PlaceTypes) (mode : String) (ty : Option String) (n : String) : Parse Parameter := do
  let own := ty <|> part.declaredType? n
  let some t := own <|> defaults.lookup n | Surface.syntaxError (← Surface.peek) s!"missing type for '{n}'"
  let opening? := inheritedOpening part defaults mode ty n
  return {name := n, ty := t, mode := inputMode part defaults mode ty n, opening?, typeRole? := if own.isNone then some n else none}

def openingField : Parse (String × Token) := do
  let t ← Surface.peek
  return (← symbol, t.unquoted)

def openingFields : Parse (List (String × Token)) := do
  if ← Surface.accept ".." then return []
  parameterNamesWith [")"] openingField

def directFields : Parse (Array Token) :=
  manyWhile (·.text == ".") (Surface.take *> parseName)

def placeIndex : Parse Expr := do
  let t ← Surface.peek
  if t.text.front.isDigit then
    discard Surface.take
    return .literal t (← Surface.number t)
  return .name (← parseName)

def placeSubscript (index : Parse Expr) : Parse Expr := do
  let t ← Surface.peek
  if t.text == "@" then
    discard Surface.take
    return .unary t (← index)
  index

def indexedFields (index : Parse Expr := placeIndex) : Parse (Expr × Array Token) := do
  discard Surface.take
  let i ← placeSubscript index
  Surface.expect "]"
  return (i, ← directFields)

def placeNames (target : Token) (rename last : Option Token) : Parse PlaceNames := do
  if let some name := rename then return .alias name
  if ← Surface.accept "(" then
    let site ← Surface.peek
    let fields ← openingFields
    Surface.expect ")"
    return .fields fields (some site)
  if let some name := last then return .alias name
  Surface.syntaxError target "expected a record field"

/-- Both a signature and a local binding describe a path. Resolving
    any subscript, including whether the slot is occupied, waits until use. -/
def selection (target : Token) (rename : Option Token)
    (index : Parse Expr := placeIndex) : Parse PlaceBinding := do
  let fields ← directFields
  let items ← manyWhile (·.text == "[") (indexedFields index)
  let last := (items.back?.map Prod.snd).getD fields
  let names ← placeNames target rename last.back?
  return ⟨target,fields.toList,names,items.toList.map fun (i,fs) => (i,fs.toList)⟩

structure WorkerNames where
  roles : List Token
  annotations : List Nat
  inherits : Bool
  lenders : List Nat

/-- A trailing unannotated role can inherit a field opening. -/
@[inline] def implicitRole (ts : Array Token) (i : Nat) : Bool :=
  !(ts[i]!.text matches "(" | ")" | ",") &&
    ts[i+1]?.any (fun t => t.text matches "," | ")" | "=" | "->" | "=>" | "<eof>" | "<indent>")

/-- Locate worker roles before specialization. A projection binds its
    root and opened names. Types, signature names and defaults may still
    be template arguments. A lender refers to a role. -/
private def readWorkerNames (ts : Array Token) (first : Nat) (defaults : Bool) : WorkerNames := Id.run do
  let mut inherits := ts[first]?.any (fun t => t.text matches ":" | "=>" | "<eof>")
  let mut names := []
  let mut groups := []
  let mut annotations := []
  let mut lenders := []
  let mut refusal := false
  let mut stop := first
  let mut inputs := true
  for i in [first:ts.size] do
    if i < stop then continue
    let t := ts[i]!
    if t.text == "=>" then break
    if defaults && (t.text matches "," | ")" | "->" | "!" | "=") then groups := names
    if t.text == "!" then
      inputs := false
      refusal := true
    if refusal && t.text != ":" then continue
    let prev := if i == first then "" else ts[i-1]!.text
    if prev == "." || (defaults && prev == "::") then continue
    if defaults && inputs && t.text == "&" && (i == first || prev == "(" || prev == ",") then continue
    if t.text == "->" then inputs := false
    if t.text == ".." then inherits := true
    if inputs && (i == stop || prev == "(" || prev == ",") then
      if ts[i+1]?.any (fun u => parameterModifier t u true) then continue
    if (prev == ".." && !ts[i+1]?.any (·.text == ":")) || prev == "=" then
      annotations := i :: annotations
    else if t.text == ":" then
      if defaults then names := groups
      -- Find the next parameter where signature normalization would
      -- insert a comma. The annotation may still contain syntax inputs.
      let mut g : Direct.Group := {kind := if inputs then .bare else .exits, closed := true}
      let mut lender := false
      for j in [i+1:ts.size] do
        let u := ts[j]!
        if g.nesting == 0 && (u.text matches "," | ")" | "!" | "->" || headerEnd.contains u.text) then break
        if ts[j+1]?.any (fun next => Direct.startsGroup g ts[j-1]! u next true) then break
        g := Direct.consume g ts[j-1]! u
        lender := lender || u.text == "@"
        if lender then
          if ts[j-1]!.text matches "@" | "|" | "&" then lenders := j :: lenders
        else if !refusal then annotations := j :: annotations
        stop := j+1
    else
      if (inputs && implicitRole ts i) || (t.text.front != '{' && t.text.contains '{') then
        inherits := true
      names := t :: names
      if defaults && inputs && prev == "&" then groups := names
      if ts[i+1]?.any startsSelector then
        if defaults then
          -- Indexes and field names can still be syntax inputs. Follow
          -- the signature's group boundaries before resolving them.
          let mut g : Direct.Group := {kind := .parenthesized,nesting := 1}
          for j in [i+1:ts.size] do
            let prior := ts[j-1]!
            let u := ts[j]!
            if g.nesting == g.level && !startsSelector u && prior.text != "." then
              if ts[j+1]?.any (fun next => Direct.startsGroup g prior u next true) then groups := names
              break
            g := Direct.consume g prior u
            stop := j+1
          continue
        if let .ok binding end_ := selection t none placeIndex {path := "",tokens:=ts,pos:=i+1} then
          stop := end_.pos
          match binding.names with
          | .alias alias => names := alias :: names
          | .fields fields _ =>
            if fields.isEmpty then inherits := true
            names := fields.map Prod.snd ++ names
          | .remaining _ => pure ()
  return ⟨names,annotations,inherits,lenders⟩

def workerNames (ts : Array Token) (first : Nat := 0) :=
  readWorkerNames ts first false

/-- A shared type applies to the whole group. An opening inherits its
    root's type only. The field names are introduced by the opening. -/
def workerDefaults (ts : Array Token) (first : Nat) :=
  (readWorkerNames ts first true).roles

/-- An initializer can call a procedure literally named `fn`. Use the
    same body test when a template supplies the keyword. -/
def workerHeader? (row : Array Token) (head : Nat) (nested : Bool) : Option WorkerNames := do
  guard (Layout.Line.headerBody row (head+1) (nested && !row[row.size-2]?.any (·.text == "?")))
  return workerNames row (head+1)

def placeBinding (index : Parse Expr) (leaf : Token → Token := id) : Parse PlaceBinding := do
  let first ← parseName
  if ← Surface.accept "=" then return ← selection (← parseName) first index
  let b ← selection first none index
  if let .alias last := b.names then return {b with names := .alias (leaf last)}
  return b

def openingTarget : Parse (String × List (String × Token)) := do
  let root ← symbol
  Surface.expect "("
  let fields ← openingFields
  Surface.expect ")"
  return (root, fields)

/-- A selected name can also start a call. Read the opening only
    when its binder is followed by the requested separator. -/
def openingBefore? (separator : Option String) : Parse (Option (Token × List PlaceBinding)) := do
  let marker ← Surface.peek
  unless (← Surface.peekAt 1).text == "(" do return none
  let .ok (root,fields) cursor := openingTarget (← get) | return none
  unless separator.all (fun required => cursor.tokens[cursor.pos]?.any (·.text == required)) do return none
  set cursor
  return some (marker.toSite.token root, [⟨marker.toSite.token root,[],.fields fields none,[]⟩])

/-- A signature introduces its selected fields as formal names. -/
def formalOpening (b : PlaceBinding) : PlaceBinding :=
  {b with names := if let .fields keys _ := b.names then .fields keys none else b.names}

/-- A selection inherits the named input's type when its annotation is
    absent. Named signatures have already been spliced. -/
def openedParameter (stop : List String) (part : HeaderPart) (mode : String) (defaults : PlaceTypes) : Parse Parameter := do
  let marker ← Surface.peek
  let n ← symbol
  let binding ← selection (marker.toSite.token n) none
  let suffix ← Surface.peek
  if suffix.text == "?" then Surface.syntaxError suffix s!"cannot open fields of vacant parameter '{n}'"
  let p ← parameter part {defaults with defaultType := none} mode (← annotation stop) n
  return {p with opening? := some (formalOpening binding)}

def Parameter.acceptsDefault (p : Parameter) := p.mode.isEmpty || p.mode == "val"

@[inline] def integerDefault? : Parse (Option (Token × Int)) := do
  unless ← Surface.accept "=" do return none
  let site ← Surface.peek
  return some (site,← Parser.declaredInteger)

def readDefault (part : HeaderPart) (ps : List Parameter) : Parse (List Parameter) := do
  unless part matches .inputs | .suffix _ do return ps
  let some (site,v) ← integerDefault? | return ps
  unless ps.all Parameter.acceptsDefault do
    Surface.syntaxError site s!"default {v} requires ordinary inputs"
  return ps.map fun p => {p with defaultValue? := some v}

/-- A written annotation takes precedence over the positional default.
    A named place type is itself a declaration. -/
def receiverTypes (part : HeaderPart) (defaults : PlaceTypes) (names : List (String × String)) : PlaceTypes :=
  match part,names with
  | .inputs, (receiver,_) :: _ =>
    if defaults.inlineOpen then {defaults with named := defaults.named.insertIfNew receiver "ref<Self>"} else defaults
  | _, _ => defaults

def namesGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) (mode : String) : Parse (List Parameter) := do
  let stop := if part matches .inputs then "=" :: stop else stop
  let names ← parameterNamesWith stop (namedSlot part mode)
  let ty ← annotation stop
  let defaults := receiverTypes part defaults names
  readDefault part (← names.mapM fun (n,m) => parameter part defaults m ty n)

/-- A loan names one typed input role. Its selection stays with the
    owner, and the ordinary reference type supplies read permission. -/
def borrowedParameter (defaults : PlaceTypes) : Parse Parameter := do
  Surface.expect "&"
  let atName ← Surface.peek
  let n ← symbol
  let some ty := defaults.named? n | Surface.syntaxError atName s!"missing named type for borrowed input '{n}'"
  return {name := n, ty := "ref<" ++ ty ++ ">", opening? := defaults.inputOpenings[n]?, typeRole? := some n}

def ordinaryGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  if (part matches .inputs) && (← Surface.peek).text == "&" then return [← borrowedParameter defaults]
  let mode ← parameterMode part
  if (part matches .inputs | .roles) && startsSelector (← Surface.peekAt 1) then
    return [← openedParameter stop part mode defaults]
  namesGroup stop part defaults mode

/-- The splice introduces local names. Its field tokens keep their lexical origins. -/
def bindInputs (d : PlaceTypes) (site : Site) (ps : List Parameter) :=
  if d.parameters.isEmpty && ps.all (·.opening?.isNone) then ps else
    let ns := d.shadowing d.parameters
    ps.map fun p => {p with
      ty := TypeNames.instantiate ns d.parameters p.ty
      opening? := p.opening?.map fun b => {b with target := site.forwarded b.target.text}}

def capturedGroup (d : PlaceTypes) : Parse (List Parameter) := do
  let marker ← Surface.take
  let name ← Surface.take
  let some result := d.groups.at? name | Surface.syntaxError name s!"unknown signature '{name.text}'"
  match result with
  | .error why => Surface.syntaxError name why
  | .ok ps => pure (bindInputs d marker.toSite ps.val)

def parameterGroup (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) := do
  if (part matches .inputs) && (← Surface.peek).text == "<captured>" then capturedGroup defaults
  else ordinaryGroup stop part defaults

def Parameter.qualified (group : String) (p : Parameter) : Parameter :=
  let path := group :: (if p.inputPath.isEmpty then [p.name] else p.inputPath)
  {p with name := slotName path, inputPath := path, opening? := none}

/-- The fields of each qualified root are contiguous in a published group. -/
def inputRoots (ps : List Parameter) : List String :=
  ps.foldr (fun p ns =>
    match p.inputPath.head? with
    | none => p.name :: ns
    | some root => if ns.head? == some root then ns else root :: ns) []

/-- Only a qualified input introduces a root distinct from its field names.
    Start the root index at the first such input. -/
def inputNames (fields : Array Parameter) (occupied : Option (Std.HashSet String))
    (group? : Option String) (next : List Parameter) : Except String (Option (Std.HashSet String)) := do
  if group?.isNone && occupied.isNone && !next.any (fun p => !p.inputPath.isEmpty) then return none
  let mut roots := match occupied with
    | some names => names
    | none => Std.HashSet.ofList (fields.toList.map Parameter.name)
  let added := match group? with
    | some root => [root]
    | none => inputRoots next
  for n in added do
    if roots.contains n then throw s!"duplicate input name '{n}'"
    roots := roots.insert n
  return some roots

def afterReceiver (defaults : PlaceTypes) : PlaceTypes :=
  if defaults.inlineOpen then {defaults with inlineOpen := false} else defaults

open scoped Pass.Recursion in
/-- The first group lends its receiver default to its first member. -/
def parameterSequence (part : HeaderPart) (defaults : PlaceTypes) (stop : List String)
    (fields : Array Parameter) (occupied : Option (Std.HashSet String)) : Parse (List Parameter) := do
  let t ← Surface.peek
  if stop.contains t.text then pure fields.toList
  else
    let entry ← if (part matches .inputs) && t.text == "<inputs>" then do
      discard Surface.take
      let root ← symbol
      Surface.expect "("
      let members ← parameterSequence part defaults [")"] #[] none
      Surface.expect ")"
      pure (some root, members.map (·.qualified root))
    else do
      pure (none, ← parameterGroup stop part defaults)
    let names ← match inputNames fields occupied entry.1 entry.2 with
      | .error why => Surface.syntaxError (← Surface.peek) why
      | .ok names => pure names
    let fields := fields ++ entry.2
    if ← Surface.accept "," then parameterSequence part (afterReceiver defaults) stop fields names
    else return fields.toList
partial_fixpoint

def parameters (stop : List String) (part : HeaderPart) (defaults : PlaceTypes) : Parse (List Parameter) :=
  parameterSequence part defaults stop #[] none

def remember (types : Std.HashMap String String) (x : Parameter) : Parse (Std.HashMap String String) := do
  if types.contains x.name then Surface.syntaxError (← Surface.peek) s!"duplicate place type for '{x.name}'"
  return types.insert x.name x.ty

def addDefaults (known : PlaceTypes) (xs : List Parameter) (named : Std.HashMap String String) (edit : Bool) : PlaceTypes :=
  let inputOpenings := xs.foldl (fun m p => match p.opening? with
    | some binding => m.insert p.name binding
    | none => m) known.inputOpenings
  let editInputs := if edit then xs.foldl (fun s p => s.insert p.name) known.editInputs else known.editInputs
  {known with assigned := xs, named, editInputs, inputOpenings, locals? := some (known.locals?.getD known.named)}

def addPlaces (known : PlaceTypes) (xs : List Parameter) (named : Std.HashMap String String) : PlaceTypes :=
  let locals? := known.locals?.map fun types => xs.foldl (fun m p => m.insert p.name p.ty) types
  {known with assigned := xs, named, locals?}

/-- Replacing an inherited header role also replaces its edit and
    opening permissions. A header-only name leaves body places alone. -/
def shadow (known : PlaceTypes) (xs : List Parameter) : PlaceTypes :=
  if known.inherited.isEmpty then known else
    xs.foldl (init := known) fun d p =>
      let n := p.name
      if !d.inherited.contains n then d else
        {d with inherited := d.inherited.erase n, named := d.named.erase n,
                locals? := some (d.locals?.getD d.named), editInputs := d.editInputs.erase n,
                inputOpenings := d.inputOpenings.erase n}

def namedDefaults (known : PlaceTypes) (part : HeaderPart) (edit := false) : Parse PlaceTypes := do
  modify declarationGroups
  let xs ← parameters ["<eof>"] part {}
  let known := shadow known xs
  let named ← xs.foldlM remember known.named
  return if part matches .roles then addDefaults known xs named edit else addPlaces known xs named

def isDefaults (ts : Array Token) :=
  let i := if ts[1]?.any (·.text == "<") then Direct.afterTypes ts 1 0 else 1
  ts[i]?.any (·.text == ":") || ts[i]?.any (·.text == "edit") && ts[i+1]?.any (·.text == ":")

def typeParameters : Parse (List Token) := do
  unless ← Surface.accept "<" do return []
  let names ← commaList placeToken
  Surface.expect ">"
  return names.toList

/-- A shared type parameter retains its token origin and can only bind
    a parameter of the same name at a use of this role. -/
def roleCursor (params : List Token) (s : Cursor) :=
  if params.isEmpty then s else
  let original := s.typeName?.getD {name? := fun _ n => some n}
  let bind := fun (site : Site) n =>
    match params.find? (·.text == n) with
    | none => original site n
    | some t => (original.parameter t.toSite site n).map fun name =>
      if name == n then Core.TypeExpr.parameterPrefix ++ n else name
  {s with typeName? := some {original with name? := bind}}

def roleParameters : Parse Unit := do
  let params ← typeParameters
  unless params.isEmpty do
    let names := params.map (·.text)
    if let .error why := Core.declaredName ("roles<" ++ String.intercalate "," names ++ ">") then
      Surface.syntaxError params.head! why
  modify (roleCursor params)

def signatureDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "signature"
  roleParameters
  let edit ← Surface.accept "edit"
  Surface.expect ":"
  namedDefaults known .roles edit

def placeDefaults (known : PlaceTypes) : Parse PlaceTypes := do
  Surface.expect "places"
  roleParameters
  if ← Surface.accept ":" then
    if known.defaultHere then
      Surface.syntaxError (← Surface.peek) "duplicate places default. Use a namespace block to change the type."
    let ty ← typeWord ["<eof>"]
    return {known with defaultType := some ty, defaultHere := true}
  namedDefaults known .places

def placeTypes (path : String) (line : Nat) (text : String) (known : PlaceTypes) : Except String PlaceTypes := do
  return (← Pass.finish (placeDefaults known) {path,tokens := ← lex path text line}).1

/-- Resolve a borrowed name at its own site. A family parameter and
    a literal in the same header can spell different frames alike. -/
def issuedFrame (route : TypeLookup) (path : String) (site : Site) (name : String) : Except String String := do
  let some lookup := route.frameNames? site | return name
  let some key := Source.issuedFrame? lookup name |
    failAt path site "S_SIGNATURE" s!"unknown frame '{name}' in the defining file"
  return key

def frameName (c : Cursor) (name : String) : Except String String := do
  let t := c.tokens[c.pos]!
  if let .signatureType id := t.role then return id
  let some route := c.typeName? | return name
  issuedFrame route c.path t.toSite name

def frameState : Parse String := do
  Surface.expect "%"
  let c ← get
  let name := ".".intercalate (← memberPath)
  return "%" ++ (← liftM (frameName c name))

/-- A named frame carries its branded places together. Each omitted exit
    preserves the input state. Core expands states in the defining module. -/
def frameStates : Parse (List String) := do
  return (← commaList frameState).toList

end Vive.Surface.Frame.Logical
