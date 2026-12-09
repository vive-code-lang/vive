-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Environment
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Expressions

/-! Closure conversion for logical bodies. Resolve free names while elaborating
    the body with its own lexical scopes. Only used places become arguments.
    Ordinary Core checking then sees the actual storage on every call edge. -/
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

def starts : Compile Bool := do
  let mut i := 2
  if (← peekAt i).text == ":" then
    while !(["=",";","<eof>"].contains (← peekAt i).text) do i := i+1
  let c := (← get).cursor
  return Logical.Layout.Line.functionBinding c.tokens (c.pos+i)

structure Selection where
  store : String
  index : Expr
  failure? : Option String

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
  if ← Surface.accept "edit" then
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
    let failure? ← if ← Surface.accept "else" then pure (some (← parseName).text)
      else Surface.expect "?" *> pure none
    let t := site.toSite.token
    let params := inputs ++ #[t ")"] ++ Logical.Direct.finish (outputs.push (t "<eof>")) 0 #[]
    return ⟨key, none, false, t "fn", params, some ⟨store,index,failure?⟩⟩
  Surface.expect "let"
  let t ← parseName
  let spec ← if ← Surface.accept ":" then some <$> parseWord ["="] else pure none
  Surface.expect "="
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
  let frame := fun _ => do
    let tail := {schema with declared := []}
    let sig ← tail.frame tail.words
    let item := Source.Field.slot {name := p.name, type := some (schema.annotation p), live := true}
    return {sig with entry := item :: sig.entry}
  schema.header file site ["private"] worker false frame

def Binding.header (b : Binding) (origin : String) (site : Source.Line) (calls : Callables)
    (defaults : PlaceTypes) (parent : LogicalExits) (ty? : Option String) (env : Option Environment)
    (worker : String) : Core.Result Logical.Header := do
  let enclose := fun h : Logical.Header =>
    let inputGroups := h.visibleInputs parent.inputGroups
    {h with headers := parent.headers, inputGroups, declaration := capturedLoans inputGroups h.declaration}
  if let some e := env then
    if b.params.isEmpty then return enclose (e.header site worker)
  let h ← if let some selection := b.selection? then do
      let some ty := ty?.bind calls.residentType? | site.problem s!"expected indexed storage '{selection.store}'"
      let defaults := {defaults with named := defaults.named.insert (symbolText b.key) ty}
      let parse := residentHeader b.fn site.file defaults worker
      pure (← Pass.finish parse {path := origin,tokens := b.params}).1
    else Logical.localHeader origin site.file parent.headers b.fn worker b.params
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

/-- Construct the places a child can name. A hidden place can satisfy
    a captured operand, while forwarding uses only visible names.
    Each reader subsequently determines which places the body uses. -/
def Enclosing.inputs {m} [Monad m] (s : Enclosing) (shadow : String → Bool)
    (storage : List String) (fresh : Nat → m String) : m Inputs := do
  let mut captures : Array Capture := #[]
  let mut names : Std.HashMap String String := {}
  for name in s.visible do
    if shadow name || s.fields.contains name then continue
    let actual := s.binding name
    let some ty := s.types[actual]? | continue
    names := names.insert actual name
    captures := captures.push ⟨name,actual,if ty.isEmpty then "word" else ty,.read⟩
  let mut visible := Std.HashSet.ofList (captures.toList.map (·.name))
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
      captures := captures.push ⟨name,actual,(s.shapes.placeType? s.types actual).get!,.read⟩
  let mut calls := {}
  for (f,call) in s.calls do
    let actuals := call.actuals.map fun (name,mode) => (names.get! name,mode)
    calls := calls.insert f {call with actuals}
    if privateName f then visible := visible.insert f
  let fields := fields.map fun (key,path) => (key,path.capture names.get!)
  let mut outer := Std.HashSet.ofList (captures.toList.map (·.name))
  let mut projections := {}
  for (member,actual) in projected do
    let root :: fields := member.splitOn "." | continue
    let some parent := names[root]? | continue
    outer := outer.erase parent
    projections := projections.insert (".".intercalate (parent::fields)) (names.get! actual)
  return ⟨visible,captures,outer,calls,fields,projections⟩

private def body (run : Compile Unit) (h : Logical.Header) (tokens : Array Token) (storage : List String) :
    Compile (State × List Capture) := do
  let s ← get
  let sig := h.declaration.procedure.get!.frame
  let scope := Std.HashSet.ofList (sig.formals.map (·.name))
  let logical ← liftM <| h.exits s.logical.get!.arithmetic s.logical.get!.qualifier
  let visible := s.cursor.placeNames.insertMany s.cursor.procedureNames.keys
  let shadow := fun key => scope.contains key || h.hides s.logical.get!.inputGroups key
  let enclosing : Enclosing :=
    ⟨visible.toList.mergeSort,fun n => (s.binding? n).getD n,s.path,s.cursor.fieldNames,s.projections,s.types,s.shapes,s.localCalls⟩
  let ⟨lexical,captures,outer,localCalls,fields,projections⟩ ← enclosing.inputs shadow storage fun _ => freshLabel
  let types := Std.HashMap.ofList (sig.formals.map fun f => (f.name,f.type.getD "word"))
  let types := types.insertMany (captures.map fun c => (c.name,c.ty))
  let child : State := {
    observed := s.observed.map fun _ => {}
    ambientArithmetic := logical.arithmetic.ambient
    procedure := h.declaration.procedure.get!.name
    signature := sig, file := s.file, scope, types, outer, localCalls, projections
    reserved := s.reserved.union outer, logical := some logical, calls := s.calls
    tables := s.tables, codes := s.codes, shapes := s.shapes, placeTypes := s.placeTypes
    cursor := {path := s.cursor.path,tokens,placeNames := scope.union lexical,logicalFrame := true,
               values? := s.cursor.values?, scalarEndpoint? := s.cursor.scalarEndpoint?}
  }
  let child := fields.foldl (fun st (alias,path) => st.bindPlace alias path) child
  let (_,compiled) ← liftM <| Pass.finish run child
  liftM compiled.checkMembers
  let used := captures.toList.filterMap fun x => compiled.captures[x.name]?.map fun m => {x with mode := m}
  return (compiled,used)

def signature (sig : Source.Signature) (captures : List Capture) (env : Option Environment) : Source.Signature :=
  let fields := captures.map fun x => Source.Field.slot {name := x.name,type := some x.ty,live := true}
  let exit := fun (e : Source.Exit) (ok : Bool) =>
    let keep := env.any fun ctx => ctx.retains (if ok then ctx.call.frame.ok else ctx.call.frame.err)
    let retained := (captures.filter fun x => keep || x.mode != .take).map (·.name)
    if e.inheritEntry && retained.length == fields.length then e
    else ⟨false,e.tokens sig.entry ++ retained⟩
  let readonly := captures.zipIdx.filterMap fun (x,i) =>
    if x.mode == .read then some (sig.formals.length+i) else none
  let logical := sig.logical.map fun m => {m with
    edits := m.edits ++ (captures.filter (·.mode == .edit)).map (·.name)
    consumed := m.consumed ++ (captures.filter (·.mode == .take)).map (·.name)}
  {sig with entry := sig.entry ++ fields, ok := exit sig.ok true, err := exit sig.err false,
            requiredReadOnly := sig.requiredReadOnly ++ readonly, logical}

private def localName (cursor : Cursor) (name : String) : Cursor :=
  -- The expression reader accepts a fragment's internal spelling only
  -- after binding. A lexical function has a name but needs no slot.
  if privateName name then {cursor with placeNames := cursor.placeNames.insert name}
  else if let some values := cursor.values? then
    if values.reflects name then
      {cursor with values? := some {values with reflects := fun n => n != name && values.reflects n}}
    else cursor
  else cursor

private def lexical (t : Token) (target : String) (c : Callable) (captures : List Capture)
    (moveAll : Bool) : Compile Unit := do
  let mut actuals := #[]
  for cap in captures do
    let actual ← if cap.mode == .take || moveAll then do
        let dst ← freshSlot cap.ty
        emit t.toSite ["move",cap.actual,dst]
        pure dst
      else pure cap.actual
    actuals := actuals.push (actual,cap.mode)
  modify fun s => {s with
    scope := s.scope.insert t.text
    calls := s.calls.insert t.text c
    cursor := localName s.cursor t.text
    localCalls := s.localCalls.insert t.text ⟨target,actuals.toList⟩}

def read (run : Compile Unit) : Compile Unit := do
  let b ← syntaxP binding
  let t := b.key
  let parent ← get
  if b.selection?.isNone && parent.scope.contains t.text then problem t s!"duplicate local '{t.text}'"
  let ⟨stem,worker,target⟩ := parent.workerName .closure (toString parent.helpers.size)
  let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
  let env ← b.spec.mapM (Environment.resolve site · stem parent.calls.parameters)
  let ty? := (← b.selection?.mapM (fun e => nameType e.store)).join
  let h ← liftM (b.header parent.cursor.path site parent.calls parent.placeTypes parent.logical.get! ty? env worker)
  let tokens ← if h.expression.isEmpty then syntaxP <| bracedBody t.text
    else pure (← liftM <| h.expressionBody parent.cursor.path).tokens
  discard <| accept ";"
  let storage := b.selection?.elim [] (fun sel => (parent.path sel.store).splitOn ".")
  let (compiled,captures) ← body run h tokens storage
  let decl := h.declaration
  let (_,c) ← liftM <| Callable.ofProcedure decl.header decl.procedure.get!
  let lifted := Source.Declaration.worker decl.header worker (signature c.frame captures env) #[]
  let generated := compiled.procedureBody lifted
  modify fun s => {s with helpers := (s.helpers.push generated) ++ compiled.helpers}
  if let some trace := compiled.observed then
    let inner : ObservedBody := ⟨compiled.locals,compiled.lines,compiled.matchGuards,trace.toObserved⟩
    modify fun s =>
      let observed := s.observed.map fun outer =>
        {outer with workers := (outer.workers.insertMany trace.workers.toList).insert worker inner}
      {s with observed}
  if let some sel := b.selection? then
    let fs := c.frame.formals.drop 1
    let names := fs.map (·.name)
    let mut index ← expressionIndex sel.index
    if captures.any (fun cap => cap.actual == index && cap.mode != .read) then
      let saved ← freshWord
      emit sel.index.site ["set",saved,index]
      index := saved
    declareCallOutputs t c fs names
    let words ← resolveOperands ("edit.call" :: target :: sel.store :: index :: names)
    captureUse (← resolveArgument sel.store) .edit
    for cap in captures do captureUse cap.actual cap.mode
    let exit := sel.failure?.elim ["?"] (fun name => ["else",name])
    return ← emit t.toSite (words ++ captures.map (·.actual) ++ exit)
  match env with
  | some e => e.construct t site target captures b.moveAll
  | none => lexical t target {c with typeParams := []} captures b.moveAll

end Vive.Surface.Frame.Closure
