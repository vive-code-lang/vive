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

private def declaredFunction (ts : Array Token) (key : Nat) :=
  let eq := if Logical.Layout.Line.word ts (key+1) ":" then
    Logical.Calls.through ts.size (fun i => !["=",":=",";"].contains ts[i]!.text) (key+2)
    else key+1
  (Logical.Layout.Line.word ts eq "=" || Logical.Layout.Line.word ts eq ":=") &&
    Logical.Layout.Line.functionBody ts (eq+1)

def stored (c : Cursor) :=
  Logical.Layout.Line.word c.tokens (c.pos+1) ":" && declaredFunction c.tokens c.pos

/-- Use the typed declaration's located operator when the author supplied one. -/
def starts (c : Cursor) (form : LocalHead) : Bool := Id.run do
  let ts := c.tokens
  let next := c.pos+1
  if let .typed eq := form then return Logical.Layout.Line.functionBody ts (eq+1)
  if Logical.Layout.Line.word ts next ":=" then return Logical.Layout.Line.functionBody ts (next+1)
  return Logical.Layout.Line.word ts c.pos "let" && declaredFunction ts next

structure Selection where
  store : String
  index : Expr
  failure? : Option String
  forwards : Bool := false

/-- A region selection names the type at the address instead of a collection. -/
def Selection.regionType? (sel : Selection) : Option String :=
  if sel.store.startsWith "region<" && sel.store.endsWith ">" then
    some ((sel.store.drop 7).dropRight 1)
  else none

structure Binding where
  key : Token
  spec : Option String
  moveAll : Bool
  fn : Token
  params : Array Token
  selection? : Option Selection := none

private def parameters (stops : List String) : Parse (Array Token) := do
  let mut params := #[]
  while !((["{",";","<eof>"] ++ stops).contains (← Surface.peek).text) do
    params := params.push (← Surface.take)
  return params

def binding : Parse Binding := do
  let site ← Surface.peek
  let compact := [":",":="].contains (← Surface.peekAt 1).text
  if site.text == "edit" && !compact then
    discard Surface.take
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
    let forwards := store.startsWith "region<" && outputs.toList.map (·.text) == ["->",".."]
    let outputs := if forwards then #[] else outputs
    let failure? ← if ← Surface.accept "else" then pure (some (← parseName).text)
      else Surface.expect "?" *> pure none
    let t := site.toSite.token
    let params := inputs ++ #[t ")"] ++ Logical.Direct.finish (outputs.push (t "<eof>")) 0 #[]
    return ⟨key, none, false, t "fn", params, some ⟨store,index,failure?,forwards⟩⟩
  unless compact do Surface.expect "let"
  let t ← parseName
  let spec ← localAnnotation
  if compact && (← Surface.peek).text == ":=" then discard Surface.take else Surface.expect "="
  let moveAll ← Surface.accept "move"
  let fn ← Surface.peek
  Surface.expect "fn"
  return ⟨t, spec, moveAll, fn, ← parameters [], none⟩

/-- The header already resolved its own scoped inputs. Resolve remaining
    qualified lenders against the places still visible for capture. -/
private def capturedLoans (groups : Source.InputGroups) (d : Source.Declaration) : Source.Declaration := Id.run do
  let needs := fun (t : String) => t.contains '@' && t.contains '.'
  unless !groups.widths.isEmpty && d.header.words.any needs do return d
  let bind := fun t => if needs t then mapAnchors t (fun n => groups.members.getD n n) else t
  let p := d.procedure.get!
  let frame := TypeNames.mapFrame p.frame bind bind
  return {d with header := {d.header with content := .text (d.header.words.map bind)}, procedure := some {p with frame}}

/-- An indexed worker always has one live editable input. Resolve its
    selection like a parameter opening and attach it like a capture.
    Authored and fragment-local names share the same exit checks. -/
private def residentHeader (site : Token) (file : Option String) (defaults : PlaceTypes)
    (worker : String) : Parse Logical.Header := do
  let marker ← Surface.peek
  let all ← Surface.accept ".."
  let root ← Surface.take
  unless placeName root.text do Surface.syntaxError root "expected a place name"
  let opening? ← if all || Logical.startsSelector (← Surface.peek) then
    some <$> Logical.selection (marker.toSite.token root.text) all none else pure none
  let p ← Logical.parameter .inputs defaults "edit" (← Logical.annotation [")"]) root.text
  let p := {p with opening? := opening? <|> p.opening?}
  unless ← Surface.accept ")" do Surface.syntaxError (← Surface.peek) "expected one resident binding"
  let schema := (← Logical.readExits defaults [p]).schema defaults
  schema.header file site ["private"] worker false

/-- Read the authored input names before assigning the method's types.
    Unannotated places remain vacant in this name-only pass. -/
private def Binding.arrowInputs? (b : Binding) (defaults : PlaceTypes) : Option (List String) := do
  guard (b.params.any (·.text == "=>"))
  let parse : Parse (List String) := do
    let paren ← Surface.accept "("
    let stop := if paren then ")" else "=>"
    let inputs ← Logical.parameters [stop] .inputs {defaults with defaultType := some "vacant"}
    if paren then Surface.expect ")"
    Surface.expect "=>"
    return inputs.map (·.name)
  let tokens := b.params.push (b.fn.toSite.token "<eof>")
  return (← (Pass.finish parse {path := "", tokens}).toOption).1

def Binding.header (b : Binding) (origin : String) (site : Source.Line) (calls : Callables)
    (defaults : PlaceTypes) (parent : LogicalExits) (ty? : Option String) (env : Option Environment)
    (worker : String) : Core.Result Logical.Header := do
  let enclose := fun h : Logical.Header =>
    let inputGroups := h.visibleInputs parent.inputGroups
    {h with headers := parent.headers, inputGroups, declaration := capturedLoans inputGroups h.declaration}
  let mut scope := parent.headers
  if let some e := env then
    if b.params.isEmpty then return enclose (e.header site worker)
    if b.params[0]!.text == "=>" then
      return enclose (e.header site worker (some (b.params.extract 1 b.params.size)))
    if let some names := b.arrowInputs? scope.defaults then scope := e.expressionScope scope names
  let h ← if let some selection := b.selection? then do
      let some ty := selection.regionType? <|> ty?.bind calls.residentType? | site.problem s!"expected indexed storage '{selection.store}'"
      let defaults := {defaults with named := defaults.named.insert (symbolText b.key) ty}
      let parse := residentHeader b.fn site.file defaults worker
      pure (← Pass.finish parse {path := origin,tokens := b.params}).1
    else Logical.localHeader origin site.file scope b.fn worker b.params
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
def Enclosing.inputs {m} [Monad m] (s : Enclosing) (shadow : String → Bool)
    (storage : List String) (fresh : Nat → m String) : m Inputs := do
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
      let name ← fresh captures.size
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
  return ⟨visible,captures,outer,calls,fields,projections⟩

/-- The explicit result of a lexical block may belong to its caller.
    Only a mixed returning/fallthrough block needs a continuation bit. -/
structure Forward where
  exits : Bool := false
  continues : Bool := false

def forwardedResults (stem : String) (frame : Source.Signature) (l : LogicalExits) : List Source.Formal :=
  l.success.zipIdx.map fun (n,i) =>
    {name := stem ++ "_result_" ++ toString i,
     type := some (((frame.formals.find? (·.name == n)).bind (·.type)).getD "word"), live := false}

/-- Convert the inferred enclosing operands into a region driver with the
    worker's original exits. The resident itself remains live on both. -/
def atAddress (site : Source.Line) (driver target : String) (f : Source.Signature) : Source.Declaration := Id.run do
  let .slot item :: rest := f.entry | panic! "missing resident parameter"
  let entry := .slot {item with type := some "word", mode := .read} :: rest
  let rename := fun (part : String) => if part.startsWith (item.name ++ ":") then item.name else part
  let fixExit := fun (e : Source.Exit) => {e with fields := e.fields.map rename}
  let frame := {f with entry, ok := fixExit f.ok, err := fixExit f.err}
  let d := Source.Declaration.worker site driver frame #[]
  let words := ["private","foreign","trusted","nounwind","noescape","proc",driver,
                "region","edit","-","via",target] ++ d.header.words.drop 3
  return {d with header := {d.header with content := .text words}}

/-- Forwarding a caller exit uses its success result types in order. -/
def returning (h : Logical.Header) (results : List Source.Formal) (defaults : List Int) : Logical.Header := Id.run do
  let d := h.declaration
  let p := d.procedure.get!
  let f := p.frame
  let names := results.map (·.name)
  let frame := {f with
    entry := f.entry ++ results.map .slot, ok := {f.ok with fields := f.ok.fields ++ names},
    logical := f.logical.map fun l => {l with success := names}}
  let first := results.length - defaults.length
  let value? := fun i => if i < first then none else defaults[i-first]?
  let outputs := results.zipIdx.map fun (r,i) =>
    {name := r.name, ty := r.type.getD "word", mode := "out", defaultValue? := value? i}
  return {h with declaration := Source.Declaration.worker d.header p.name frame #[], outputs}

end Vive.Surface.Frame.Closure
