-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Environment
import Vive.Surface.Frame.Declaration

/-! Closure conversion for logical bodies. Resolve free names while elaborating
    the body with its own lexical scopes. Only used places become arguments.
    Ordinary Core checking then sees the actual storage on every call edge. -/
namespace Vive.Surface.Frame.Closure

/-- A record opened between alias formation and capture parks its
    fields in individual locals. Capture the current physical owner. -/
def captureOwner (path : NamedPlace) (resolve : String → String) : NamedPlace :=
  let key := ".".intercalate (("#" ++ path.root) :: path.fields)
  match (resolve key).splitOn "." with
  | root :: fields => {path with root,fields}
  | [] => path

def starts : Compile Bool := do
  let mut i := 2
  if (← peekAt i).text == ":" then
    while !(["=",";","<eof>"].contains (← peekAt i).text) do i := i+1
  return (← peekAt i).text == "=" && ((← peekAt (i+1)).text == "fn" ||
    ((← peekAt (i+1)).text == "move" && (← peekAt (i+2)).text == "fn"))

private def readHeader (name : String) : Compile Logical.Header := do
  let t ← peek
  expect "fn"
  let start := (← get).cursor.pos
  while !(["{",";","<eof>"].contains (← peek).text) do discard take
  let st ← get
  let c := st.cursor
  let signature := #[t.toSite.token "private",t,t.toSite.token name] ++ c.tokens.extract start c.pos
  let h ← liftM <| Logical.parseTokens c.path st.file (signature.push ((← peek).toSite.token "<eof>"))
    (defaults := st.placeTypes)
  return {h with declaration := st.calls.nominals.declaration h.declaration}

/-- The child inherits lexical bindings, including already lifted closures.
    A place shadowed by a new formal can still be needed by an older closure.
    Give such hidden inputs fresh names before lowering either call. -/
private def body (run : Compile Unit) (h : Logical.Header) (tokens : Array Token) :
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
  for n in visible.toList.mergeSort do
    if scope.contains n || s.cursor.fieldNames.contains n then continue
    let actual := (s.binding? n).getD n
    let some ty := s.types[actual]? | continue
    let ty := if ty.isEmpty then "word" else ty
    types := types.insert n ty
    outer := outer.insert n
    names := names.insert actual n
    captures := captures.push ⟨n,actual,ty,.read⟩
  -- Hidden inputs are still captured but cannot satisfy an unwritten argument.
  let lexical := scope.union outer
  let paths := (s.cursor.fieldNames.toList.filter (!scope.contains ·.1)).map fun (key,path) =>
    (key,captureOwner path s.path)
  let hidden := s.localCalls.toList.flatMap (fun (_,call) => call.actuals.map Prod.fst)
  for actual in hidden ++ paths.flatMap (·.2.inputs) do
    unless names.contains actual do
      let n ← freshLabel
      let ty := s.types.get! actual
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
  expect "let"
  let t ← name
  let parent ← get
  if parent.scope.contains t.text then problem t s!"duplicate local '{t.text}'"
  let annotation ← if ← accept ":" then some <$> wordsUntil ["="] else pure none
  expect "="
  let moveAll ← accept "move"
  let ⟨stem,worker,target⟩ := parent.workerName "closure" (toString parent.helpers.size)
  let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
  let env ← annotation.mapM (Environment.resolve site · stem parent.calls.parameters)
  let h ← match env, (← peekAt 1).text with
    | some e, "{" =>
      expect "fn"
      pure (e.header site worker)
    | _, _ => readHeader worker
  let tokens ← if h.expression.isEmpty then syntaxP <| bracedBody t.text
    else pure (← liftM <| h.expressionBody parent.cursor.path).tokens
  discard <| accept ";"
  let (compiled,captures) ← body run h tokens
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
  match env with
  | some e => e.construct t site target captures moveAll
  | none => lexical t target {c with typeParams := []} captures moveAll

end Vive.Surface.Frame.Closure
