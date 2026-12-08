-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Environment
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Expressions

/-! Closure conversion for logical bodies. Resolve free names while elaborating
    the body with its own lexical scopes. Only used places become arguments.
    Ordinary Core checking then sees the actual storage on every call edge. -/
namespace Vive.Surface.Frame.Closure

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
  return (← peekAt i).text == "=" && ((← peekAt (i+1)).text == "fn" ||
    ((← peekAt (i+1)).text == "move" && (← peekAt (i+2)).text == "fn"))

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
    let params := #[t "(",site] ++ inputs ++ #[t ")"] ++ outputs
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

def Binding.header (b : Binding) (origin : String) (site : Source.Line) (calls : Callables)
    (defaults : PlaceTypes) (parent : LogicalExits) (ty? : Option String) (env : Option Environment)
    (worker : String) : Core.Result Logical.Header := do
  let enclose := fun h : Logical.Header =>
    let inputGroups := h.visibleInputs parent.inputGroups
    {h with headers := parent.headers, inputGroups, declaration := capturedLoans inputGroups h.declaration}
  if let some e := env then
    if b.params.isEmpty then return enclose (e.header site worker)
  let mut headers := parent.headers
  if let some selection := b.selection? then
    let some ty := ty?.bind calls.residentType? | site.problem s!"expected indexed storage '{selection.store}'"
    headers := {defaults := {defaults with named := defaults.named.insert (symbolText b.key) ty}}
  let h ← Logical.localHeader origin site.file headers b.fn worker b.params
  if b.selection?.isSome && h.inputs.length != 1 then site.problem "expected one resident binding"
  return enclose {h with declaration := calls.nominals.declaration h.declaration}

/-- The child inherits lexical bindings, including already lifted closures.
    A place shadowed by a new formal can still be needed by an older closure.
    Give such hidden inputs fresh names before lowering either call. -/
private def body (run : Compile Unit) (h : Logical.Header) (tokens : Array Token) (storage : List String) :
    Compile (State × List Capture) := do
  let s ← get
  let sig := h.declaration.procedure.get!.frame
  let scope := Std.HashSet.ofList (sig.formals.map (·.name))
  let logical ← liftM <| h.exits s.logical.get!.arithmetic s.logical.get!.qualifier
  let mut types := Std.HashMap.ofList (sig.formals.map fun f => (f.name,f.type.getD "word"))
  let mut captures : Array Capture := #[]
  let mut names : Std.HashMap String String := {}
  let mut outer : Std.HashSet String := {}
  let visible := s.cursor.placeNames.insertMany s.cursor.procedureNames.keys
  let shadow := fun key => scope.contains key || h.hides s.logical.get!.inputGroups key
  for n in visible.toList.mergeSort do
    if shadow n || s.cursor.fieldNames.contains n then continue
    let actual := (s.binding? n).getD n
    let some ty := s.types[actual]? | continue
    let ty := if ty.isEmpty then "word" else ty
    types := types.insert n ty
    outer := outer.insert n
    names := names.insert actual n
    captures := captures.push ⟨n,actual,ty,.read⟩
  -- Hidden inputs are still captured but cannot satisfy an unwritten argument.
  let lexical := scope.union outer
  let paths := (s.cursor.fieldNames.toList.filter (!shadow ·.1)).map fun (key,path) =>
    (key,captureOwner path s.path storage)
  let hidden := s.localCalls.toList.flatMap (fun (_,call) => call.actuals.map Prod.fst)
  for actual in hidden ++ paths.flatMap (·.2.inputs) do
    unless names.contains actual do
      let n ← freshLabel
      let ty := (s.shapes.placeType? s.types actual).get!
      names := names.insert actual n
      types := types.insert n ty
      outer := outer.insert n
      captures := captures.push ⟨n,actual,ty,.read⟩
  let mut localCalls := {}
  for (f,call) in s.localCalls do
    let actuals := call.actuals.map fun (name,mode) => (names.get! name,mode)
    localCalls := localCalls.insert f {call with actuals}
  let child : State := {
    observed := s.observed.map fun _ => {}
    ambientArithmetic := logical.arithmetic.ambient
    procedure := h.declaration.procedure.get!.name
    signature := sig, file := s.file, scope, types, outer, localCalls
    reserved := s.reserved.union outer, logical := some logical, calls := s.calls
    tables := s.tables, codes := s.codes, shapes := s.shapes, placeTypes := s.placeTypes
    cursor := {path := s.cursor.path,tokens,placeNames := lexical,logicalFrame := true,
               values? := s.cursor.values?, scalarEndpoint? := s.cursor.scalarEndpoint?}
  }
  let child := paths.foldl (fun st (alias,path) =>
    st.bindPlace alias (path.capture names.get!)) child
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
  if let some values := cursor.values? then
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
