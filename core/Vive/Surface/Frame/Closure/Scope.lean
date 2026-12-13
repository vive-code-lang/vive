-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Environment
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.LocalSyntax

/-! Resolve the header and enclosing places of a lexical closure before
    the lowerer or the source reader visits its body. -/
namespace Vive.Surface.Frame.Closure

/-- The disjoint subtrees along a selected member's path. Within each
    subtree a direct projection and all its aliases share one capture. -/
private def siblings (shapes : RecordShapes) (root ty : String) : List String → List String
  | [] => []
  | selected :: path =>
    ((shapes.fields ty).toOption.getD []).flatMap fun (field,t) =>
      let child := root ++ "." ++ field
      if field == selected then siblings shapes child t path else [child]

/-- When one member holds the selected collection, capture disjoint
    siblings by their own physical place. Paths in the same sibling
    share a single capture. -/
private def sibling (root : String) : List String → List String → Option (String × List String)
  | a :: path, b :: storage =>
    let child := root ++ "." ++ a
    if a == b then sibling child path storage else some (child,path)
  | _,_ => none

/-- A record opened between alias formation and capture parks its
    fields in individual locals. Capture the current physical owner. -/
def captureOwner (path : NamedPlace) (resolve : String → String) (storage : List String := []) : NamedPlace :=
  let key := ".".intercalate (("#" ++ path.root) :: path.fields)
  match (resolve key).splitOn "." with
  | root :: fields =>
    let sibling? := if storage.head? == some root then sibling root fields (storage.drop 1) else none
    let (root,fields) := sibling?.getD (root,fields)
    {path with root,fields}
  | [] => path

def stored (c : Cursor) :=
  (Logical.typedInitializer? c.tokens c.pos).any (fun eq => Logical.Layout.Line.functionBody c.tokens (eq+1))

/-- Use the typed declaration's located operator when the author supplied one. -/
def starts (c : Cursor) (form : LocalHead) : Bool := Id.run do
  let ts := c.tokens
  let next := c.pos+1
  if let .typed eq := form then return Logical.Layout.Line.functionBody ts (eq+1)
  return Logical.Layout.Line.word ts next ":=" && Logical.Layout.Line.functionBody ts (next+1)

structure Selection where
  source : Token
  index : Expr
  fallback? : Option Token

def Selection.failure? (sel : Selection) := sel.fallback?.map Token.text

def Selection.store (sel : Selection) := sel.source.text

/-- A region selection names the type at the address instead of a collection. -/
def Selection.regionType? (sel : Selection) : Option String :=
  if sel.store.startsWith "region<" && sel.store.endsWith ">" then
    some ((sel.store.drop 7).dropRight 1)
  else none

structure Binding where
  key : Token
  spec : Option Token
  moveAll : Bool
  fn : Token
  params : Array Token
  selection? : Option Selection := none

private def parameters (stops : List String) : Parse (Array Token) :=
  Parser.manyWhile (fun t => !([";","<indent>","<eof>"] ++ stops).contains t.text) Surface.take

def binding : Parse Binding := do
  let site ← Surface.peek
  let compact := [":",":="].contains (← Surface.peekAt 1).text
  if site.text == "edit" && !compact then
    discard Surface.take
    let source ← Surface.peek
    let store ← parseWord ["["]
    Surface.expect "["
    let index ← valueExpression
    Surface.expect "]"
    Surface.expect "as"
    let inputs := (← parameters ["->","?","else"]).filter (·.text != ",")
    let key ← match inputs.toList with
      | first :: second :: _ => pure (if first.text == ".." then second else first)
      | [first] => pure first
      | [] => Surface.syntaxError site "expected the name of the selected resident"
    let outputs ← parameters ["?","else"]
    let failure? ← if ← Surface.accept "else" then pure (some (← parseName))
      else Surface.expect "?" *> pure none
    let t := site.toSite.token
    let params := inputs ++ #[t ")"] ++ Logical.Direct.finish (outputs.push (t "<eof>")) 0 #[]
    return ⟨key, none, false, t "fn", params, some ⟨{source with text:=store},index,failure?⟩⟩
  let t ← parseName
  let atType ← Surface.peekAt 1
  let spec := (← localAnnotation).map atType.toSite.token
  Surface.expect ":="
  let moveAll ← Surface.accept "move"
  let fn ← Surface.peek
  Surface.expect "fn"
  return ⟨t, spec, moveAll, fn, ← parameters [], none⟩

/-- Earlier names in a typed group have no colon of their own. -/
private def groupName? (calls : Callables) (t : Token) : Option String := do
  let row ← calls.bodySites[t.sourceLine-1]?
  let local_ ← row.fragment
  Replacement.lookup row.changes (t.sourceColumn-1) none fun first width offset => do
    let key := (local_.source.drop first).take width
    guard (offset == 0 && Identifier.valid key && (local_.keys[key]?).any (·.declared))
    return key

/-- The worker signature keeps its authored names, including when a
    grouped formal shadows a private binding with the same spelling. -/
private def workerRoles (b : Binding) (calls : Callables) : Binding × List (String × String) := Id.run do
  if b.selection?.isSome || calls.bodySites.isEmpty then return (b,[])
  let first := b.params.find? fun t => t.text == "=>" || privateName t.text
  unless first.any (·.text != "=>") do return (b,[])
  let mut params := b.params
  let mut roles := []
  let tokens := b.params.push (b.fn.toSite.token "<eof>")
  let mut annotationEnd := 0
  for i in [:params.size] do
    let t := params[i]!
    if t.text == "=>" then break
    if t.text == ":" && i >= annotationEnd then
      if let .ok _ end_ := Logical.annotation (")" :: "!" :: Logical.headerEnd) {path := "",tokens,pos := i} then
        annotationEnd := end_.pos
    unless privateName t.text do continue
    let role? := if let .spelling name := t.role then some name else groupName? calls t
    let some role := role? | continue
    params := params.set! i {t with role := .spelling role}
    -- An anchor using the same spelling as a generated name still
    -- refers to the enclosing place. Only binders introduce aliases.
    if i >= annotationEnd then roles := (t.text,role) :: roles
  return ({b with params},roles)

/-- References inside the worker still have the private spelling.
    Only a formal can shadow the enclosing place. -/
private def shadows (h : Logical.Header) (roles : List (String × String)) : List (String × NamedPlace) :=
  roles.filterMap fun (key,role) => do
    let f ← h.declaration.procedure.get!.frame.formals.find? (·.name == role)
    return (key,⟨f.type.getD "word",role,[],[]⟩)

/-- Lenders use the worker's own formal names. Resolve the remaining
    qualified lenders against the places still visible for capture. -/
def capturedLoans (h : Logical.Header) (fields : List (String × NamedPlace)) : Logical.Header := Id.run do
  let groups := h.inputGroups
  if groups.widths.isEmpty && fields.isEmpty then return h
  let needs := fun (t : String) => t.contains '@' && (!fields.isEmpty || t.contains '.')
  let d := h.declaration
  unless d.header.words.any needs do return h
  let source := fun n =>
    let name := groups.members.getD n n
    ((fields.lookup name).map (·.root)).getD name
  let bind := fun t => if needs t then mapAnchors t source else t
  let p := d.procedure.get!
  let frame := TypeNames.mapFrame p.frame bind bind
  let header := {d.header with content := .text (d.header.words.map bind)}
  return {h with declaration := {d with header,procedure := some {p with frame}}}

/-- An indexed worker always has one live editable input. Resolve its
    selection like a parameter opening and attach it like a capture.
    Authored and fragment-local names share the same exit checks. -/
private def residentHeader (site : Token) (file : Option String) (defaults : PlaceTypes)
    (worker : String) : Parse Logical.Header := do
  let marker ← Surface.peek
  let all ← Surface.accept ".."
  let root ← parseName
  let opening? ← if all || Logical.startsSelector (← Surface.peek) then
    some <$> Logical.selection (marker.toSite.token root.text) all none else pure none
  let p ← Logical.parameter .inputs defaults "edit" (← Logical.annotation [")"]) root.text
  let p := {p with opening? := opening? <|> p.opening?}
  unless ← Surface.accept ")" do Surface.syntaxError (← Surface.peek) "expected one resident binding"
  let schema := (← Logical.readExits defaults [p]).schema defaults
  schema.header file site ["private"] worker false

def Binding.header (b : Binding) (origin : String) (site : Source.Line) (calls : Callables)
    (defaults : PlaceTypes) (parent : LogicalExits) (ty? : Option String) (env : Option Environment)
    (worker : String) : Core.Result (Logical.Header × List (String × NamedPlace)) := do
  let (b,roles) := workerRoles b calls
  let enclose := fun h : Logical.Header =>
    let inputGroups := h.visibleInputs parent.inputGroups
    ({h with headers := parent.headers,inputGroups},shadows h roles)
  let mut scope := parent.headers
  if let some e := env then
    if b.params.isEmpty then return enclose (e.header site worker)
    if b.params[0]!.text == "=>" then
      return enclose (e.header site worker (some (b.params.extract 1 b.params.size)))
    if let some arrow := b.params.findIdx? (·.text == "=>") then
      let h ← Logical.provisionalHeader origin scope b.fn (b.params.extract 0 (arrow+1))
      scope := e.expressionScope scope (h.inputs.map (·.name))
  let h ← if let some selection := b.selection? then do
      let some ty := selection.regionType? <|> ty?.bind calls.residentType? | site.problem s!"expected indexed storage '{selection.store}'"
      let defaults := {defaults with named := defaults.named.insert (symbolText b.key) ty}
      let parse := residentHeader b.fn site.file defaults worker
      pure (← Pass.finish parse {path := origin,tokens := b.params}).1
    else Logical.localHeader origin site.file scope b.fn worker b.params calls.typeName?
  return enclose {h with declaration := calls.nominals.declaration h.declaration h.resolved}

structure Enclosing where
  visible : List String
  binding : String → String
  path : String → String
  fields : NamedPlaces
  projected : Std.HashMap String String
  types : Std.HashMap String String
  shapes : RecordShapes
  calls : Std.HashMap String LocalCall

structure Inputs where
  visible : Std.HashSet String
  captures : Array Capture
  outer : Std.HashSet String
  calls : Std.HashMap String LocalCall
  fields : List (String × NamedPlace)
  projections : Std.HashMap String String

def captureTypes (types : Std.HashMap String String) (captures : Array Capture) :=
  captures.foldl (fun ts c => ts.insert c.name c.ty) types

/-- Construct the places a child can name. A hidden place can satisfy
    a captured operand, while forwarding uses only visible names.
    Each reader subsequently determines which places the body uses. -/
def Enclosing.inputs (s : Enclosing) (hide : String → Bool) (storage : List String)
    (aliases : List (String × NamedPlace) := []) : Inputs := Id.run do
  let shadow := fun key => hide key || aliases.any (·.1 == key)
  let size := s.visible.length
  let mut captures : Array Capture := .mkEmpty size
  let mut names : Std.HashMap String String := .emptyWithCapacity size
  let mut visible : Std.HashSet String := .emptyWithCapacity size
  for name in s.visible do
    if shadow name || s.fields.contains name then continue
    let actual := s.binding name
    let some ty := s.types[actual]? | continue
    names := names.insert actual name
    visible := visible.insert name
    captures := captures.push ⟨name,actual,if ty.isEmpty then "word" else ty,.read⟩
  let mut outer := visible
  let root := storage.headD ""
  let members := (s.types[root]?).elim [] (fun ty => siblings s.shapes root ty (storage.drop 1))
  let projected := s.projected.toList ++ members.map fun name => (name,name)
  let fields := (s.fields.toList.filter (!shadow ·.1)).map fun (key,path) =>
    (key,captureOwner path s.path storage)
  let hidden := s.calls.toList.flatMap (fun (_,call) => call.actuals.map Prod.fst)
  for actual in hidden ++ fields.flatMap (·.2.inputs) ++ projected.map Prod.snd do
    unless names.contains actual do
      -- Fragment locals have numeric addresses. Hidden backing places
      -- use a separate private name shared by lowering and replay.
      let name := Identifier.privatePrefix ++ "capture" ++ toString captures.size
      names := names.insert actual name
      outer := outer.insert name
      captures := captures.push ⟨name,actual,(s.shapes.placeType? s.types actual).get!,.read⟩
  let mut calls := {}
  for (f,call) in s.calls do
    let actuals := call.actuals.map fun (name,mode) => (names.get! name,mode)
    calls := calls.insert f {call with actuals}
    if privateName f then visible := visible.insert f
  let fields := fields.map fun (key,path) => (key,path.capture names.get!)
  let mut projections := {}
  for (member,actual) in projected do
    let root :: fields := member.splitOn "." | continue
    let some parent := names[root]? | continue
    outer := outer.erase parent
    projections := projections.insert (".".intercalate (parent::fields)) (names.get! actual)
  return ⟨visible,captures,outer,calls,aliases ++ fields,projections⟩

/-- Convert the inferred enclosing operands into a region driver with the
    worker's original exits. The resident itself remains live on both. -/
def atAddress (site : Source.Line) (driver target : String) (f : Source.Signature) : Source.Declaration := Id.run do
  let .slot item :: rest := f.entry | panic! "missing resident parameter"
  let entry := .slot {item with type := some "word", mode := .read} :: rest
  let rename := fun (part : String) => if part.startsWith (item.name ++ ":") then item.name else part
  let fixExit := fun (e : Source.Exit) => {e with fields := e.fields.map rename}
  let frame := {f with entry, ok := fixExit f.ok, err := fixExit f.err}
  let d := Source.Declaration.worker site driver frame #[]
  let words := ["private","extern","region","proc",driver,"=","edit","-","via",target] ++ d.header.words.drop 3
  return {d with header := {d.header with content := .text words}}

end Vive.Surface.Frame.Closure
