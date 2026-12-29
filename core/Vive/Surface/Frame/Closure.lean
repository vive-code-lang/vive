-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Scope
import Vive.Surface.Frame.Statements.Bindings

/-! Closure conversion for logical bodies. Resolve free names while elaborating
    the body with its own lexical scopes. Only used places become arguments.
    Ordinary Core checking then sees the actual storage on every call edge. -/
namespace Vive.Surface.Frame.Closure

private def body (run : Compile Unit) (b : Binding) (h : Logical.Header) (tokens : Array Token) (storage : List String)
    (editor? : Option EditTarget) (bindings : WorkerBindings)
    (pass : CapturePass)
    (receiver? : Option (Environment × List Capture) := none) : Compile (Logical.Header × State × List Capture) := do
  let s ← get
  let scope := Std.HashSet.ofList (h.declaration.procedure.get!.frame.formals.map (·.name))
  let scope := scope.insertMany (bindings.aliases.map Prod.fst)
  let shadow := fun key => scope.contains key || h.hides s.logical.inputGroups key
  let enclosing : Enclosing :=
    ⟨s.cursor.placeNames.toArray,s.bindings,s.path,s.cursor.fieldNames,s.projections,s.types,s.shapes,s.localCalls⟩
  let groups := b.groups? s.calls s.signature.entry
  let inputs := enclosing.inputs shadow storage bindings.aliases groups b.spec.isSome bindings.members
  let (inputs,h) := receiver?.elim (inputs,h) fun (env,xs) => inputs.onReceiver env xs h b.fn.toSite
  let shapes := receiver?.elim s.shapes fun (env,xs) => s.shapes.add (env.declaration (receiverFields xs))
  let ⟨lexical,captures,outer,localCalls,fields,projections,roles⟩ := inputs
  let h := capturedLoans h inputs.allFields
  let sig := h.declaration.procedure.get!.frame
  let logical := h.exits s.logical.arithmetic s.logical.qualifier
  let types := sig.formals.foldl (fun ts f => ts.insert f.name (f.type.getD "word"))
    (Std.HashMap.emptyWithCapacity captures.all.size)
  let types := captureTypes types captures.all
  let calls := workerCalls s.calls b h shapes shadow bindings
  let bind := calls.workerTokens s.cursor.placeNames
  let tokens := bind tokens
  let tokens ← if !h.expression.isEmpty then
      let expr := {h with expression := bind h.expression}
      liftM (expr.expressionBody s.cursor.path {} calls.placeVisible)
    else if h.inputGroups.widths.isEmpty then pure tokens
    else pure <| Logical.markedInputs (← liftM <| Logical.InputGroup.bind s.cursor.path h.inputGroups tokens true calls.placeVisible)
  let memberFields := Std.HashMap.ofList roles
  -- Only a lexical borrow still names the supplier's place. Stored and
  -- moving functions capture individual values in their own slots.
  let importedPlaces : ImportedPlaces := if groups.isNone || s.importedPlaces.isEmpty then {} else
    captures.all.foldl (init := {}) fun names c =>
      (s.importedPlaces[c.actual]?).elim names (names.insert c.name)
  let child : State := {
    -- Nested captures use the same fixed roots as ordinary named places.
    bindings := roles.foldl (fun names (key,p) =>
      (names.insert key p.root).insert ("#" ++ p.root) p.root)
      (.emptyWithCapacity (2 * memberFields.size))
    slotLabels := h.declaration.sourceSlots
    calls
    observed := s.observed.map fun _ => {}
    procedure := h.declaration.procedure.get!.name
    signature := sig, file := s.file, scope, types, outer, localCalls, projections
    editor?, blockValue? := editor?.map fun _ => .resident, capturePass := pass
    reserved := s.reserved.union outer, logical
    tables := s.tables, codes := s.codes, shapes, placeTypes := s.placeTypes, importedPlaces
    cursor := {s.cursor with tokens, pos := 0, placeNames := lexical.union scope, fieldNames := memberFields,
                             placeVisible := calls.placeVisible}
  }
  let child := fields.foldl (fun st (alias,path) => st.bindPlace alias path) child
  let (h,child) ← if h.needsResultType then do
      let ty ← liftM (Statements.expressionType child)
      let h := h.withResultType ty
      let child := {child with
        signature := h.declaration.procedure.get!.frame
        types := child.types.insert anonymousResult ty
        logical.declaration := h.declaration.header}
      pure (h,child)
    else pure (h,child)
  let child := child.physicalBindings
  let (addresses,child) := match b.loanInputs? s.calls h outer child.types with
    | none => ([],child)
    | some (refs,uses) => (refs,{child with types := child.types.insertMany refs,captures := uses})
  let (_,compiled) ← liftM <| Pass.finish run child
  let modes := captures.modes s.calls s.file compiled.captures
  let used := captures.all.filterMap fun x => modes[x.name]?.map fun m => {x with mode := m}
  return (h,compiled,borrowedCaptures addresses (captures.inOrder used))

/-- At this point the worker has resolved private slots and aliases. Its
    original body positions are still available before closure lifting. -/
private def fragmentBody? (parent s : State) (site : Site) (nested : List Source.ScopedPlace) : Option Source.WorkerBody := do
  guard (s.calls.workerOwner? site).isSome
  let tokens := s.cursor.tokens
  let operands := Thunk.mk fun _ => Id.run do
    let hidden := Std.HashMap.ofList <| nested.filterMap fun x =>
      x.call?.map fun c => (c.keyword,x.start)
    let mut until_ := (0,0)
    let mut uses := #[]
    for t in tokens do
      let pos := (t.line,t.sourceColumn)
      if pos.1 < until_.1 || (pos.1 == until_.1 && pos.2 < until_.2) then continue
      if let some stop := hidden[pos]? then
        until_ := stop
        continue
      if t.text matches "<indent>" | "return" | ";" | "<dedent>" | "<eof>" then continue
      let key := match t.role with
        | .groupInput path => Text.before path '.'
        | _ => t.placeKey.unquoted.text
      uses := uses.push (pos,key)
    return uses
  let point := fun s : State => (s.logical.declaration.number,s.logical.declaration.column)
  return ⟨point s,point parent,site.line,operands⟩

private def lexical (b : Binding) (target : String) (c : Callable) (frame : Source.Signature)
    (captures : List Capture) (body? : Option Source.WorkerBody) : Compile Unit := do
  let t := b.key
  let mut actuals := #[]
  for cap in captures do
    let actual ← if cap.mode == .take || b.moveAll then do
        let dst ← freshSlot ((← placeType cap.actual).getD cap.ty)
        emit t.toSite ["move",cap.actual,dst]
        pure dst
      else pure cap.actual
    actuals := actuals.push (actual,cap.mode)
  modify fun s =>
    let calls := s.calls.insertLocal t c
    let localCalls := s.localCalls.insert (localWorkerKey t.text) ⟨target,actuals.toList,frame⟩
    let values? := match calls.valueNames? s.shapes s.logical.qualifier (declaresLocal localCalls) with
      | none => s.cursor.values?
      | some names => some {names with selected? := s.cursor.values?.bind (·.selected?)}
    let places := s.cursor.placeNames
    let placeNames := if privateName t.text then places.insert t.text else places
    {s with scope := s.scope.insert t.text, calls, localCalls
            scopeNames := s.scopedName t target (call? := some ⟨(b.fn.line,b.fn.sourceColumn),c.frame,body?⟩)
            cursor := {s.cursor with values?, placeNames}}

private def wrap (r : EditResult) (compiled : State) : State :=
  let resume := ["return",r.destination.name,EditExit.resume.tag] ++ r.outputs.map (·.name) ++ r.kept EditExit.resume.tag
  let lines := compiled.lines.map fun l => match l.words with
    | ["return","ok"] => {l with content := .text resume}
    | ["return",dst,tag] => if dst == r.destination.name then {l with content := .text (l.words ++ r.kept tag)} else l
    | _ => l
  {compiled with lines}

private def dispatch (site : Site) (place : String) (result : EditResult) (actual : Source.Formal → String) : Compile Unit := do
  let arms ← result.arms.mapM fun arm => do
    let s ← get
    let places ← match arm.exit with
      | .resume => result.outputs.mapM (fun f => resolveArgument (actual f))
      | .leave ok true =>
        if s.editor?.isNone then pure (if ok then s.logical.success else s.logical.failure)
        else arm.types.mapM fun ty => freshSlot (s.calls.resultPlace ty).ty
      | .leave _ false => pure []
    pure (arm,places, ← freshLabel)
  let branches := arms.map fun (arm,places,dst) =>
    arm.exit.tag :: places ++ arm.kept.map (·.actual) ++ ["->",dst]
  emit site ("match" :: Core.Syntax.Variants.matchArgs place branches)
  for (arm,places,dst) in arms do
    Expressions.mark site dst
    if let .leave ok _ := arm.exit then
      Statements.finishExit site ok places (← get).editor?

def read (run : Compile Unit) : Compile Token := do
  let b ← syntaxP binding
  if let some t := b.params.back? then
    if t.text == "=>" then problem t "expected an expression after '=>'"
  let t := b.key
  let parent ← get
  let ⟨stem,worker,target⟩ := parent.workerName .closure (toString parent.helpers.size)
  let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
  if b.selection?.isNone then
    parent.checkLocal t
    liftM <| Callable.checkName site t.text
    let key? := (parent.calls.nominalsAt t.toSite).bindings[t.text]?
    if parent.calls.parameters.contains t.text || key?.any (fun key => (parent.calls.byteDeclaration? key).isNone) then
      problem t s!"closure '{t.text}' conflicts with a type. Rename the closure."
  let env ← liftM <| b.spec.mapM (Environment.resolve parent.calls site · stem parent.calls.parameters)
  let ty? ← b.selection?.bindM (fun e => nameType e.store)
  let (h,bindings) ← liftM (b.header parent.cursor.path site parent.calls parent.cursor.typeName?
    parent.placeTypes parent.logical ty? env worker)
  let (h,bindings) := b.boundHeader h bindings parent.calls parent.signature.entry parent.outer parent.types parent.file
    (!parent.bindings.isEmpty || !parent.cursor.fieldNames.isEmpty)
  let tokens ← if h.expression.isEmpty then syntaxP (readBlock t.text) else pure #[]
  discard <| accept ";"
  let storage ← match b.selection? with
    | none => pure []
    | some sel => do pure ((← resolveOperand sel.source).splitOn ".")
  let editor? := b.selection?.map fun _ => EditTarget.nested stem parent.editor? parent.signature parent.logical
  let pass := parent.capturePass.child (env.any (·.shared))
  let (h,compiled,captures) ← body run b h tokens storage editor? bindings pass
  if let some e := env then e.checkCaptures t captures
  -- The lexical pass fixes the stored fields. A worker that reads through
  -- the receiver resolves those places again against the resulting record.
  let receiver? := env.filter (·.projects parent.shapes captures)
  let pending := receiver?.isSome || compiled.capturePass == .deferred
  if pending && parent.capturePass != .body then
    modify fun s => {s with capturePass := .deferred}
  let (h,compiled,extra) ← if pending && parent.capturePass == .body then
      body run b h tokens storage editor? bindings .body (receiver?.map (·,captures))
    else pure (h,compiled,captures)
  let decl := h.declaration
  let proc := decl.procedure.get!
  -- A stored function already has its specialized method.
  let original ← if let some e := env then
      pure {e.call with frame := proc.frame}
    else Prod.snd <$> liftM (Callable.ofProcedure decl.header proc)
  let result? := compiled.editor?.bind fun e =>
    e.result? (Interface.applied (nominalName parent.calls stem "choice") parent.calls.parameters) proc.frame compiled.types captures
      (compiled.lines.any (·.words == ["return","ok"]))
  let (compiled,c) ← match result? with
    | none => pure (compiled,original)
    | some r => do
      let shape := r.declaration
      modify fun s => {s with shapes := s.shapes.add shape, helpers := s.helpers.push {header := {site with content := .text shape}}}
      let (_,c) ← liftM <| Callable.ofProcedure decl.header {proc with frame := r.frame proc.frame}
      pure (wrap r compiled,c)
  let frame := compiled.editor?.elim c.frame (·.refusal c.frame captures)
  let lifted := Source.Declaration.worker decl.header worker (signature frame extra env) #[]
  let generated := compiled.procedureBody lifted (lifted := true)
  -- A nested callable belongs to this authored body even when its
  -- implementation is lifted into a separate worker.
  let nested := (generated.scopedPlaces?.getD []).filter (·.call?.isSome)
  modify fun s => {s with helpers := (s.helpers.push generated) ++ compiled.helpers,
                           scopedPlaces := nested ++ s.scopedPlaces}
  if let some trace := compiled.observed then
    let inner := compiled.observedBody trace
    modify fun s =>
      let observed := s.observed.map fun outer =>
        {outer with workers := (outer.workers.insertMany trace.workers.toList).insert worker inner}
      {s with observed}
  if let some sel := b.selection? then
    let mut index ← expressionIndex sel.index
    if sel.regionType?.isSome || captures.any (fun cap => cap.actual == index && cap.mode != .read) ||
        parent.calls.groupCoordinate parent.signature.entry parent.outer [] index then
      index ← captureWord sel.index.site index
    let fs := original.frame.formals.drop 1
    let actual := editorPlace bindings.aliases
    let names := fs.map actual
    declareCallOutputs t original fs names b.params
    let names ← match result? with
      | none => pure names
      | some r => do
        let slot ← freshSlot (parent.calls.resultPlace r.destination.type.get! parent.path).ty
        pure ((c.frame.formals.drop 1).dropLast.map actual ++ [slot])
    let args ← if sel.regionType?.isSome then do
        let ⟨_,driver,call⟩ := parent.workerName .closure (toString parent.helpers.size ++ "_at")
        let adapter := atAddress decl.header driver target lifted.procedure.get!.frame
        modify fun s => {s with helpers := s.helpers.push adapter}
        pure ("call" :: call :: index :: names)
      else do
        captureUse (← resolveArgument sel.store) .edit
        handlerCall t.toSite "edit.call" target sel.store (index :: names)
    let words ← resolveOperands args
    for cap in captures do
      captureAs cap.actual cap.mode (compiled.editor?.any fun e => !e.localMoves.contains cap.name)
    let exit := (← sel.fallback?.mapM controlLabel).elim ["?"] (fun key => ["else",key.text])
    let words := words ++ captures.map (·.actual)
    emit t.toSite (words ++ exit)
    if let some r := result? then dispatch t.toSite names.getLast! r actual
    return t
  match env with
  | some e => e.construct t site target captures b.moveAll receiver?.isSome
  | none =>
    lexical b target {(writtenLabels h c captures) with typeParams := []} lifted.procedure.get!.frame captures
      (fragmentBody? parent compiled b.fn.toSite nested)
  return t

end Vive.Surface.Frame.Closure
