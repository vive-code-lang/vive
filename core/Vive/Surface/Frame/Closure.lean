-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Scope
import Vive.Surface.Frame.Statements.Bindings

/-! Closure conversion for logical bodies. Resolve free names while elaborating
    the body with its own lexical scopes. Only used places become arguments.
    Ordinary Core checking then sees the actual storage on every call edge. -/
namespace Vive.Surface.Frame.Closure

private def body (run : Compile Unit) (at_ : Site) (h : Logical.Header) (tokens : Array Token) (storage : List String)
    (editor? : Option EditTarget) (aliases : List (String × NamedPlace)) : Compile (Logical.Header × State × List Capture) := do
  let s ← get
  let scope := Std.HashSet.ofList (h.declaration.procedure.get!.frame.formals.map (·.name))
  let shadow := fun key => scope.contains key || h.hides s.logical.inputGroups key
  let enclosing : Enclosing :=
    ⟨s.cursor.placeNames.toList.mergeSort,fun n => (s.binding? n).getD n,s.path,s.cursor.fieldNames,s.projections,s.types,s.shapes,s.localCalls⟩
  let ⟨lexical,captures,outer,localCalls,fields,projections⟩ := enclosing.inputs shadow storage aliases
  let h := capturedLoans h fields
  let sig := h.declaration.procedure.get!.frame
  let logical := h.exits s.logical.arithmetic s.logical.qualifier
  let projections := projections.insertMany h.inputGroups.members
  let types := Std.HashMap.ofList (sig.formals.map fun f => (f.name,f.type.getD "word"))
  let types := captureTypes types captures
  let workerFormals := match s.fragment? at_ with
    | some inputs => sig.formals.foldl (fun m f => m.insert f.name inputs.definition) s.workerFormals
    | none => s.workerFormals.filter (fun name _ => !shadow name)
  let child : State := {
    workerFormals
    observed := s.observed.map fun _ => {}
    ambientArithmetic := logical.arithmetic.ambient
    procedure := h.declaration.procedure.get!.name
    signature := sig, file := s.file, scope, types, outer, localCalls, projections
    editor?, blockValue? := editor?.map fun _ => .resident
    reserved := s.reserved.union outer, logical, calls := s.calls
    tables := s.tables, codes := s.codes, shapes := s.shapes, placeTypes := s.placeTypes
    cursor := {s.cursor with tokens, pos := 0, placeNames := scope.union lexical, fieldNames := {}}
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
  let (_,compiled) ← liftM <| Pass.finish run child
  let used := captures.filterMap fun x => compiled.captures[x.name]?.map fun m => {x with mode := m}
  return (h,compiled,used.toList)

private def localName (calls : Callables) (cursor : Cursor) (binding : Token) : Cursor :=
  let name := binding.text
  -- The expression reader accepts a fragment's internal spelling only
  -- after binding. A lexical function has a name but needs no slot.
  if privateName name then {cursor with placeNames := cursor.placeNames.insert name}
  else if let some values := cursor.values? then
    if Callables.reservedValue name || (calls.scopeAt? binding.toSite).any (·.nominals.contains name) then
      let source := fun site => (calls.owner? site).map fun s => (s.file,s.instance?)
      let scope := source binding.toSite
      let operation? := fun (t : Token) =>
        if t.text == name && source t.toSite == scope then none else values.operation? t
      {cursor with values? := some {values with operation?}}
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
    calls := s.calls.insertLocal t c
    cursor := localName s.calls s.cursor t
    localCalls := s.localCalls.insert t.text ⟨target,actuals.toList⟩}

private def wrap (r : EditResult) (compiled : State) : State :=
  let locals := r.outputs.map fun f => f.name ++ ":" ++ f.type.getD "word"
  let resume := ["return",r.destination.name,EditExit.resume.tag] ++ r.outputs.map (·.name) ++ r.kept EditExit.resume.tag
  let lines := compiled.lines.map fun l => match l.words with
    | ["return","ok"] => {l with content := .text resume}
    | ["return",dst,tag] => if dst == r.destination.name then {l with content := .text (l.words ++ r.kept tag)} else l
    | _ => l
  {compiled with lines, locals := compiled.locals ++ locals.toArray}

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
  emit site (["match",place] ++ List.intercalate ["|"] branches)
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
  if b.selection?.isNone && parent.scope.contains t.text then problem t s!"duplicate local '{t.text}'"
  let ⟨stem,worker,target⟩ := parent.workerName .closure (toString parent.helpers.size)
  let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
  if b.selection?.isNone then liftM <| Callable.checkName site t.text
  let env ← liftM <| b.spec.mapM (Environment.resolve parent.calls site · stem parent.calls.parameters)
  let ty? := (← b.selection?.mapM (fun e => nameType e.store)).join
  let (h,aliases) ← liftM (b.header parent.cursor.path site parent.calls parent.placeTypes parent.logical ty? env worker)
  let tokens ← if h.expression.isEmpty then do
      let ts ← syntaxP <| readBlock t.text
      if h.inputGroups.widths.isEmpty then pure ts
      else pure <| Logical.markedInputs (← liftM <| Logical.InputGroup.bind parent.cursor.path h ts true)
    else liftM <| h.expressionBody parent.cursor.path
  discard <| accept ";"
  let storage ← match b.selection? with
    | none => pure []
    | some sel => do pure ((← resolveOperand sel.source).splitOn ".")
  let editor? := b.selection?.map fun _ => EditTarget.nested stem parent.editor? parent.signature parent.logical
  let (h,compiled,captures) ← body run b.fn.toSite h tokens storage editor? aliases
  let decl := h.declaration
  let proc := decl.procedure.get!
  let (_,original) ← liftM <| Callable.ofProcedure decl.header proc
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
  let lifted := Source.Declaration.worker decl.header worker (signature frame captures env) #[]
  let generated := compiled.procedureBody lifted
  modify fun s => {s with helpers := (s.helpers.push generated) ++ compiled.helpers}
  if let some trace := compiled.observed then
    let inner := compiled.observedBody trace
    modify fun s =>
      let observed := s.observed.map fun outer =>
        {outer with workers := (outer.workers.insertMany trace.workers.toList).insert worker inner}
      {s with observed}
  if let some sel := b.selection? then
    let mut index ← expressionIndex sel.index
    if sel.regionType?.isSome || captures.any (fun cap => cap.actual == index && cap.mode != .read) then
      let saved ← freshWord
      emit sel.index.site ["set",saved,index]
      index := saved
    let fs := original.frame.formals.drop 1
    let actual := editorPlace aliases
    let names := fs.map actual
    declareCallOutputs t original fs names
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
        pure ("edit.call" :: target :: sel.store :: index :: names)
    let words ← resolveOperands args
    for cap in captures do
      captureAs cap.actual cap.mode (compiled.editor?.any fun e => !e.localMoves.contains cap.name)
    let exit := (← sel.fallback?.mapM controlLabel).elim ["?"] (fun key => ["else",key.text])
    let words := words ++ captures.map (·.actual)
    emit t.toSite (words ++ exit)
    if let some r := result? then dispatch t.toSite names.getLast! r actual
    return t
  match env with
  | some e => e.construct t site target captures b.moveAll
  | none => lexical t target {c with typeParams := []} captures b.moveAll
  return t

end Vive.Surface.Frame.Closure
