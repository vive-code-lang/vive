-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure.Scope
import Vive.Surface.Frame.Expressions.Lower

/-! Closure conversion for logical bodies. Resolve free names while elaborating
    the body with its own lexical scopes. Only used places become arguments.
    Ordinary Core checking then sees the actual storage on every call edge. -/
namespace Vive.Surface.Frame.Closure

private def body (run : Compile Forward) (h : Logical.Header) (tokens : Array Token) (storage : List String) :
    Compile (State × List Capture × Forward) := do
  let s ← get
  let sig := h.declaration.procedure.get!.frame
  let scope := Std.HashSet.ofList (sig.formals.map (·.name))
  let logical ← liftM <| h.exits s.logical.get!.arithmetic s.logical.get!.qualifier
  let shadow := fun key => scope.contains key || h.hides s.logical.get!.inputGroups key
  let enclosing : Enclosing :=
    ⟨s.cursor.placeNames.toList.mergeSort,fun n => (s.binding? n).getD n,s.path,s.cursor.fieldNames,s.projections,s.types,s.shapes,s.localCalls⟩
  let ⟨lexical,captures,outer,localCalls,fields,projections⟩ ← enclosing.inputs shadow storage fun _ => freshLabel
  let projections := projections.insertMany h.inputGroups.members
  let types := Std.HashMap.ofList (sig.formals.map fun f => (f.name,f.type.getD "word"))
  let types := captureTypes types captures
  let child : State := {
    observed := s.observed.map fun _ => {}
    ambientArithmetic := logical.arithmetic.ambient
    procedure := h.declaration.procedure.get!.name
    signature := sig, file := s.file, scope, types, outer, localCalls, projections
    reserved := s.reserved.union outer, logical := some logical, calls := s.calls
    tables := s.tables, codes := s.codes, shapes := s.shapes, placeTypes := s.placeTypes
    cursor := {path := s.cursor.path,tokens,placeNames := scope.union lexical,logicalFrame := true,
               values? := s.cursor.values?, scalarEndpoint? := s.cursor.scalarEndpoint?, isTable := s.cursor.isTable}
  }
  let child := fields.foldl (fun st (alias,path) => st.bindPlace alias path) child
  let (forward,compiled) ← liftM <| Pass.finish run child
  liftM compiled.checkMembers
  let used := captures.filterMap fun x => compiled.captures[x.name]?.map fun m => {x with mode := m}
  return (compiled,used.toList,forward)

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

def emitCallerReturn (t : Site) (results : List Source.Formal) : Compile Unit := do
  let exits := (← get).logical.get!
  for (r,dst) in results.zip exits.success do
    let src ← resolveArgument r.name
    if r.type == some "word" then emit t ["set",dst,src]
    else emit t ["move",src,dst]
  closeTo 0
  for n in exits.clearSuccess do emit t ["clear",n]
  emit t ["return","ok"]

def read (run : Option String → Compile Forward) : Compile Token := do
  let b ← syntaxP binding
  if let some t := b.params.back? then
    if t.text == "=>" then problem t "expected an expression after '=>'"
  let t := b.key
  let parent ← get
  if b.selection?.isNone && parent.scope.contains t.text then problem t s!"duplicate local '{t.text}'"
  let ⟨stem,worker,target⟩ := parent.workerName .closure (toString parent.helpers.size)
  let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
  if b.selection?.isNone then liftM <| Callable.checkName site t.text
  let env ← b.spec.mapM (Environment.resolve site · stem parent.calls.parameters)
  let ty? := (← b.selection?.mapM (fun e => nameType e.store)).join
  let h ← liftM (b.header parent.cursor.path site parent.calls parent.placeTypes parent.logical.get! ty? env worker)
  let tokens ← if h.expression.isEmpty then do
      let ts ← syntaxP <| bracedBody t.text
      if h.inputGroups.widths.isEmpty then pure ts
      else pure <| Logical.markedInputs (← liftM <| Logical.InputGroup.bind parent.cursor.path h ts true)
    else pure (← liftM <| h.expressionBody parent.cursor.path).tokens
  discard <| accept ";"
  let storage := b.selection?.elim [] (fun sel => (parent.path sel.store).splitOn ".")
  let outer := b.selection?.any (·.forwards)
  let results := if outer then forwardedResults stem parent.signature parent.logical.get! else []
  let declared := if outer then returning h results parent.logical.get!.resultDefaults else h
  let resume := stem ++ "_resume"
  let (compiled,used,forward) ← body (run (if outer then some resume else none)) declared tokens storage
  let h := if forward.exits then declared else h
  let flag? ← if forward.continues then do
      let flag ← freshWord
      emit t.toSite ["set",flag,"0"]
      pure (some flag)
    else pure none
  let captures := used ++ (flag?.map fun flag => (⟨resume,flag,"word",.edit⟩ : Capture)).toList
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
    if sel.regionType?.isSome || captures.any (fun cap => cap.actual == index && cap.mode != .read) then
      let saved ← freshWord
      emit sel.index.site ["set",saved,index]
      index := saved
    declareCallOutputs t c fs names
    let args ← if sel.regionType?.isSome then do
        let ⟨_,driver,call⟩ := parent.workerName .closure (toString parent.helpers.size ++ "_at")
        let adapter := atAddress decl.header driver target lifted.procedure.get!.frame
        modify fun s => {s with helpers := s.helpers.push adapter}
        pure ("call" :: call :: index :: names)
      else do
        captureUse (← resolveArgument sel.store) .edit
        pure ("edit.call" :: target :: sel.store :: index :: names)
    let words ← resolveOperands args
    for cap in captures do captureUse cap.actual cap.mode
    let exit := sel.failure?.elim ["?"] (fun name => ["else",name])
    let words := words ++ captures.map (·.actual)
    if let some flag := flag? then
      let yes ← freshLabel
      let no ← freshLabel
      emitBranch t.toSite words yes no
      emit t.toSite [yes ++ ":"]
      emitCallerReturn t.toSite results
      emit t.toSite [no ++ ":"]
      emit t.toSite (["eq",flag,"1"] ++ exit)
    else
      emit t.toSite (words ++ exit)
      if forward.exits then emitCallerReturn t.toSite results
    return t
  match env with
  | some e => e.construct t site target captures b.moveAll
  | none => lexical t target {c with typeParams := []} captures b.moveAll
  return t

end Vive.Surface.Frame.Closure
