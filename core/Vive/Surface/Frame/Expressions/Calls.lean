-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallRole
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.Expressions.Evaluator
import Vive.Source.Procedure

/-! Bind call operands to live input slots and publish results on the selected exit. -/

namespace Vive.Surface.Frame

private def CallOperand.edits : CallOperand → Nat
  | .place _ => 0
  | .window _ a b => (mayEdit a).toNat + (mayEdit b).toNat
  | .resident e => (mayEdit e).toNat

namespace Expressions

/-- Check the argument against the resolved contract before lowering it to a slot.
    A caller may need to change both its own declaration and the call. -/
private def callInputPlace? (t : Token) (callee : Callable) (f : Source.Formal)
    (site : Site) (arg : Expr) (mode : String) : Compile (Option (Token × List String)) := do
  let contract := callee.mode f
  let canBorrow := contract.argument.isEmpty || (contract.argument == "edit" && f.type.any (·.startsWith "ref<"))
  let marker := if !callee.logical || (mode == "&" && canBorrow) then mode else contract.argument
  if marker.isEmpty && mode.isEmpty then return none
  -- An indexed loan evaluates its subscripts as a regular borrow expression.
  if marker == "&" && mode == marker && ((fieldPath arg).1 matches .index ..) then return none
  let place := placePath (if arg matches .window .. then wireSource arg else arg)
  let reason ← match place with
    | some (n,_) =>
      if marker.isEmpty || marker == "&" then pure none
      else readOnlyReason? (← resolve n.text) (marker == "move")
    | none => pure none
  if mode == marker && reason.isNone && place.isSome then return place
  let declared := if contract.parameter.isEmpty then "" else contract.parameter ++ " "
  let formal := declared ++ f.name ++ f.type.elim "" (":" ++ ·)
  let names := (← get).cursor.fieldNames
  let hint := if marker.isEmpty then s!" Remove '{mode}' from the argument."
    else match place with
      | some (n,fields) => if mode == marker then "" else if arg matches .window .. then
          s!" Prefix the window with '{marker}'."
        else
          let named := names.toList.findSome? fun (alias,path) => do
            guard (path.items.isEmpty && "#" ++ path.root == n.text)
            return alias :: (← path.fields.isPrefixOf? fields)
          let path := ".".intercalate (named.getD (n.text :: fields))
          s!" Pass '{marker} {path}'."
      | none => s!" Bind the argument to a local place and pass it with '{marker}'."
  let issue := reason.elim "" (" " ++ ·)
  syntaxP <| Surface.parseError (site.token "") "S_CALL"
    s!"'{t.text}' declares '{formal}' at {← declarationSite callee.origin}.{issue}{hint}"

private def windowOperand? (t : Token) (callee : Callable) (formal : Source.Formal)
    (mode : String) (e : Expr) (index : Expr → Compile String) : Compile (Option String) := do
  let some w ← arrayWindow? e | return none
  discard <| callInputPlace? t callee formal e.site w.path.base mode
  return some (← w.openView e.site index (mode == "edit") none formal.type)

private def Destination.locate (d : Destination) (ty : String) : Compile String :=
  match d with
  | .temporary => do
    let slot ← freshSlot ty
    modify fun s => {s with newlyDeclared := slot :: s.newlyDeclared}
    return slot
  | .place n => pure n
  | .word n => do if ← isFixedInteger ty then freshSlot ty else pure n
  | .bind token true => declare token ty
  | .forwarded token | .bind token false => bindLocal token ty

private def Destination.expectedType : Destination → Compile (Option String)
  | .temporary => pure none
  | .place name | .word name => placeType name
  | .bind t true => do return (← get).placeTypes.named[t.text]?
  | .forwarded t | .bind t false => do return (← nameType t.text) <|> (← get).placeTypes.named[t.text]?

/-- Each store selects one resident. Capture its index on first use,
    before any later effects. -/
private structure Resident where
  parent? : Option Nat
  store : String
  ty : String
  coordinate : Option String
  index : String
  elem : String
  paths : List (String × List String) := []
  deriving Inhabited

private structure Residents where
  rows : Array Resident := #[]
  windows : ResidentWindows := {}

/-- Split at each subscript. Fields before the first index belong to the
    root. Subsequent fields are relative to the selected element. -/
private partial def Resident.path (arg : Expr) (steps : List (Expr × List String) := []) :
    Expr × List (Expr × List String) :=
  match fieldPath arg with
  | (.index root _ index, fields) => Resident.path root ((index,fields) :: steps)
  | _ => (arg,steps)

private def Resident.select (previous : Array Resident) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String) : Compile (Array Resident × Nat) := do
  let (base,steps) := Resident.path arg
  discard <| callInputPlace? t c f arg.site base mode
  let place ← resolvePlace t base
  captureUse place.root .edit
  let mut rs := previous
  let mut parent? := none
  let mut path := place.root :: place.fields
  for (index,fields) in steps do
    let store := String.intercalate "." path
    let names := (← get).path
    let coord := match index with
      | .name n => some (names n.text)
      | .literal _ n => some (toString n)
      | _ => none
    if let some i := rs.findIdx? (fun r => r.parent? == parent? && r.store == store) then
      unless coord.isSome && rs[i]!.coordinate == coord do
        problem t "indexed edits of one store must share one named or literal index"
      parent? := some i
    else
      let ty ← match parent? with
        | none => pure ((← fieldType? base).getD "")
        | some i => liftM <| (← get).shapes.project rs[i]!.elem path
      let some elem := (← get).calls.residentType? ty | problem t "expected editable indexed storage"
      let value ← eval index
      let saved ← freshWord
      emit index.site ["set",saved,value]
      rs := rs.push {parent?,store,ty,coordinate := coord,index := saved,elem}
      parent? := some (rs.size - 1)
    path := fields
  let some i := parent? | problem t "expected an indexed place"
  return (rs.modify i (fun r => {r with paths := (f.name,path) :: r.paths}),i)

private partial def Resident.coordinates (rs : Array Resident) (r : Resident) : List String :=
  r.index :: r.parent?.elim [] (fun i => Resident.coordinates rs rs[i]!)

/-- Build the innermost call first. A leaf supplies its whole resident.
    An enclosing editor projects its child stores and any sibling fields
    together, so no worker receives both a parent and part of that parent. -/
private def Residents.operation (inputs : Residents) (t : Token) (callee : Callable)
    (actuals : List String) : Compile (List String) := do
  let ⟨rs,cuts⟩ := inputs
  let formals := callee.frame.formals
  if !callee.preflightRefusal || (← get).localCalls.contains t.text then
    problem t "indexed edits require a logical procedure with no fresh outputs on refusal"
  let mut rows := []
  let mut row := "resident"
  let mut children := Array.replicate rs.size ([] : List (String × String))
  for r in rs, i in [:rs.size] do
    while formals.any (fun f => f.name == row || f.name == row ++ "_index") do row := row ++ "_"
    rows := (i,row,r) :: rows
    if let some parent := r.parent? then
      children := children.modify parent ((row,r.store) :: ·)
    row := row ++ "_"
  let leaves := rows.filter fun (i,_,_) => children[i]!.isEmpty
  let projection := fun (f : Source.Formal) => leaves.findSome? fun (_,n,r) =>
    (r.paths.lookup f.name).map fun path => cuts.address f.name (String.intercalate "." (n :: path))
  let kept := (formals.zip actuals).filter fun (f,_) => (projection f).isNone
  let live := fun name ty => ({name,type := some ty,live := true} : Source.Formal)
  let mut inputs := leaves.map (fun (_,n,r) => (live n r.elem,n)) ++
    (kept.map fun (f,a) => ({f with type := f.type <|> callee.frame.resultType f.name},a)) ++
    cuts.operands.map fun (name,v) => (live name "word",v)
  let mut args := formals.map fun f => (projection f).getD f.name
  let mut inner? := none
  for (i,n,r) in rows do
    let mut rest := inputs.tail
    if !children[i]!.isEmpty then
      let members := children[i]! ++ r.paths.map fun (k,fs) => (k,String.intercalate "." fs)
      rest := inputs.filter fun (f,_) => (members.lookup f.name).isNone
      args := args.map fun name => match members.lookup name with
        | none => name
        | some "" => cuts.address name n
        | some path => cuts.address name (n ++ "." ++ path)
    let slots := live n r.elem :: rest.map Prod.fst
    let sig : Source.Signature :=
      {entry := slots.map Source.Field.slot, ok := callee.editorExit slots, err := callee.editorExit slots false}
    let action := match inner? with
      | none => Source.Instruction.invoke ⟨t.text,Source.Call.parse args,.propagate⟩
      | some target => .text (["edit.call",target] ++ args ++ ["?"])
    let identity := String.intercalate "\n" (action.words ++ slots.map (fun f => f.type.getD "word"))
    let suffix := "call_" ++ toString (← get).helpers.size
    let whole := leaves.length == 1 && inner?.isNone && cuts.suffixes.isEmpty
    let moduleKey? := callEditorKey? (← get).calls t.text r.elem args whole
    let worker ← internWorker .exchange suffix (identity := identity) (moduleKey? := moduleKey?) fun name parent => do
      let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
      let body := #[{site with content := action},{site with content := .text ["return","ok"]}]
      return Source.Declaration.worker site name.declaration sig body
    if i == 0 then
      return ["edit.call",worker.target,r.store,r.index] ++ rest.map Prod.snd
    let index := n ++ "_index"
    args := [n,index] ++ rest.map (·.1.name)
    inputs := rest ++ [(live n r.ty,r.store),(live index "word",r.index)]
    inner? := some worker.target
  problem t "expected a selected resident"

private def inferResultStorage (residents : Residents) (t : Token) (c : Callable) (args : Std.HashMap String String)
    (dests : Option (Array Destination)) (expected : Option String) : Compile Callable := do
  if c.typeParams.isEmpty then return c
  let mut evidence := #[]
  for f in c.inputs do
    if let some (elem,fields) := residents.rows.findSome? (fun r => (r.paths.lookup f.name).map (r.elem,·)) then
      let ty ← liftM <| (← get).shapes.project elem fields
      evidence := evidence.push (f,residents.windows.input (← get).calls f.name ty (c.mode f == .edit))
      continue
    let name := args.get! f.name
    if let some ty ← placeType name then evidence := evidence.push (f,ty)
    else if name.front.isDigit then evidence := evidence.push (f,"word")
  if let some ds := dests then
    for (f,d) in c.successResults.toArray.zip ds do
      if let some ty ← d.expectedType then evidence := evidence.push (f,ty)
  match (← get).calls.inferExpression c evidence expected with
  | .ok resolved => pure resolved
  | .error why => problem t s!"{t.text}: {why}"

private def Residents.add (inputs : Residents) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String)
    (later : Bool) (saved : WindowCaptures) : Compile (Residents × WindowCaptures) := do
  let root := residentRoot arg
  let (rows,i) ← Resident.select inputs.rows eval t c f root mode
  let saved := if mayEdit root then {} else saved
  let .window _ _ first count := arg | return ({inputs with rows},saved)
  let parent := capturedParent root (Resident.coordinates rows rows[i]!)
  let width := windowCount parent "" count true
  let stride := (← cellFormat? (← fieldType? root)).elim 1 (·.layout.bytes)
  let (from_,n,next) ← windowBounds eval first width later saved stride
  return (⟨rows,inputs.windows.add c f.name from_ n⟩,next)

private def inputOperand (a : Expr) : Expr × String :=
  match a with
  | .unary op e => if ["edit","move","&"].contains op.text then (e,op.text) else (a,"")
  | _ => (a,"")

/-- Expression calls and explicit frames acquire the same loan at the
    operand's position, before any subsequent operand runs. -/
private def Evaluator.callInput (eval : Evaluator) (t : Token) (callee : Callable) (f : Source.Formal)
    (a arg : Expr) (mode : String) (hint : Option String) : Compile String := do
  if let some (parent,_) ← byteProjection? a then
    discard <| callInputPlace? t callee f a.site parent mode
    return ← eval.value a none hint
  if let some (n,fields) ← callInputPlace? t callee f a.site arg mode then
    if mode == "&" then
      let refType := f.type.filter (·.startsWith "ref<")
      let expected ← if callee.typeParams.isEmpty then refType.mapM freshSlot else pure none
      return ← (← resolvePlace n arg).borrow n expected
    return ← resolve (".".intercalate (n.text :: fields))
  eval.input a (some ((← get).shapes.inputType a f hint)) hint

/-- Until the call starts, refusal must release each computed take input.
    At the call edge only owners promised back on refusal need cleanup. -/
private structure TemporaryOwner where
  formal : String
  site : Site
  place : String

private def TemporaryOwner.dropOnRefusal (owner : TemporaryOwner) : Compile Unit :=
  closeOnExit owner.site ["drop",owner.place] false

private structure SuppliedInputs where
  names : Std.HashMap String String
  windows : Std.HashMap String String
  residents : Residents
  owners : Array TemporaryOwner

private def Evaluator.captureInputs (eval : Evaluator) (t : Token) (callee : Callable)
    (args : Array Expr) (hints : Std.HashMap String String) : Compile SuppliedInputs := Observe.group do
  let mut owners : Array TemporaryOwner := #[]
  let mut residents : Residents := {}
  let mut names : Std.HashMap String String := {}
  let mut windows : Std.HashMap String String := {}
  let mut views : Callables.ViewReads := {}
  let mut saved : WindowCaptures := {}
  let last ← lastInputEdit args id
  let mut changes : Option InputEdits := none
  for h : i in [:args.size], f in callee.inputs do
    let mut a := args[i]
    if let .window root site first count := a then
      if let some selected := Callables.selectedWindow? root then
        a := .window selected site first count
    if let some producer := producer? a then
      a ← eval.selectProducer a producer
      -- The temporary denotes the result. Calling the producer may have
      -- changed a cut captured by an earlier window argument.
      saved := {}
    a := ((← get).bufferWindows.cut? f.type a).getD a
    let (arg,mode) := inputOperand a
    let bits := (← bitField? bindingType a).isSome
    let range := if bits then none else some arg
    let indexed := (fieldPath (residentRoot arg)).1 matches .index ..
    let shared := mode == "&" && f.type.any (·.startsWith "ref<")
    let sibling := indexed && (shared || (mode.isEmpty && (range matches some (.window ..)))) &&
      args.any (editsResident arg shared)
    if let some view ← windowOperand? t callee f mode arg eval.coordinateInput then
      names := names.insert f.name view
      if mayEdit arg then saved := {}
      continue
    if (indexed && mode == "edit") || sibling then
      let (next,bounds) ← residents.add eval.coordinateInput t callee f arg mode (i < last) saved
      residents := next
      saved := bounds
      names := names.insert f.name f.name
      continue
    if let some (.window root site first count) := range then
      unless (← get).cursor.logicalFrame && (mode.isEmpty || mode == "edit") do
        problem (site.token "[") "expected a window argument with offset and count"
      discard <| callInputPlace? t callee f a.site arg mode
      let projected := (root matches .window ..) || (← heldDescriptor? root).isSome || (← byteProjection? root).isSome
      let name ← if projected then
        eval.value (if mode == "edit" then .unary (a.site.token "edit") root else root)
      else if let some path ← sharedSequence? root (f.type.getD "") eval.coordinateInput then pure path else do
        let place ← resolvePlace (site.token "[") root
        captureUse place.root (callee.mode f)
        pure (String.intercalate "." (place.root :: place.fields))
      if mayEdit root then saved := {}
      let receiver := if projected then .name (root.site.token name) else root
      let width := windowCount receiver name count
      let (value,next) ← windowActual eval.coordinateInput name first width (i < last) saved
      saved := next
      names := names.insert f.name name
      windows := windows.insert f.name value
      continue
    if mayEdit a then saved := {}
    let hint := callee.inputHint f <|> hints[f.name]?
    let temporary ← if mode.isEmpty && (computedInput arg || bits) && callee.mode f == .take then do
      if let some v ← eval.application? arg hint none then pure (some v)
      else
        let ty ← hint.elim (bindingType arg) pure
        some <$> eval.value arg (some (← freshSlot ty))
    else pure none
    let v ← if let some n := temporary then pure n
      else eval.callInput t callee f a arg mode hint
    let copyWord ← if callee.logical || f.byValue || !mode.isEmpty then pure false
      else match f.type with
        | some ty => pure (ty == "word")
        | none => pure ((← placeType v).all fun ty => ty.isEmpty || ty == "word")
    let mut snap? := none
    if mode.isEmpty && i < last && !(← get).calls.parameters.isEmpty then
      if let some ty := (← placeType v).filter (← get).calls.abstractInput then
        let edits ← changes.elim (InputEdits.collect (← get).path (editedOperands none) args) pure
        changes := some edits
        if i < edits.getD (some v) 0 then snap? := some ty
    let value ← if copyWord || snap?.isSome then Observe.read v do
      let tmp ← freshSlot (snap?.getD "word")
      emit arg.site [if copyWord then "set" else "dup",tmp,v]
      pure tmp
      else if mode.isEmpty then hold arg v (i < last) else pure v
    if mode.isEmpty then
      let s ← get
      views := views.add s.calls callee f s.types value i
    names := names.insert f.name value
    if temporary.isSome then
      let s ← get
      unless (← placeType value).any (s.calls.canForget s.shapes) do
        let owner : TemporaryOwner := ⟨f.name,a.site,value⟩
        owner.dropOnRefusal
        owners := owners.push owner
  -- A later operand can edit the parent. Open the loans after it finishes.
  for (_,formal,ty) in views.windows do
    let dst ← openWholeView t.toSite (names.get! formal) ty
    names := names.insert formal dst
  return {names,windows,residents,owners}

private def publishSuccess (t : Token) (callee : Callable) (success : List Source.Formal)
    (names : Std.HashMap String String) (destinations : Array String)
    (expected : Option String) : Compile (Array String) := do
  -- A taken input returned on success still occupies the caller's original
  -- place. Stage it before tuple assignments can overwrite another result.
  let published ← success.toArray.mapM fun f => do
    let src := names.get! f.name
    unless f.live do return src
    let dst ← resultSlot t.toSite ((← placeType src).getD (f.type.getD "word"))
    emit t.toSite ["move",src,dst]
    return dst
  if let #[result] := published then
    let dst := destinations[0]?
    if let some (ty,conversion) ← callee.resultConversion? (← get).shapes placeType result dst expected then
      let out ← dst.elim (freshSlot ty) pure
      match conversion with
      | .integer domain => integerInto t.toSite (some domain) out result
      | .boolWord => emit t.toSite ["bool-word",out,result]
      | .requiresCast actual =>
        let place := if out == anonymousResult then "The result" else s!"'{out}'"
        syntaxP <| parseError t "S_TYPE"
          s!"{place} expects {ty}. '{t.text}' returns {actual}. Use {ty}(value) to check the conversion."
      return #[out]
  if destinations.isEmpty then return published
  for (src,dst) in published.zip destinations do publishResult t.toSite dst src
  return destinations

def Evaluator.lowerCall (eval : Evaluator) (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none)
    (test? : Option TestedCall := none) : Compile (Array String) := do
  let ⟨t,_,callee⟩ := call
  let args ← call.operands
  let hints ← if !callee.typeParams.isEmpty then do
    let results ← match dests with
      | some ds => ds.toList.mapM Destination.expectedType
      | none => pure [expected]
    let s ← get
    pure <| s.calls.nestedHints callee args.toList s.shapes
      (fun n => s.shapes.placeType? s.types (s.path n)) results
  else pure {}
  -- A result may borrow a later input, so evaluate all supplied actuals
  -- before allocating vacant result storage and substituting loan origins.
  let declared := (← get).newlyDeclared
  let enclosing := (← get).closing
  let ⟨places,windows,residents,owners⟩ ← eval.captureInputs t callee args hints
  let mut names := places
  let callee ← inferResultStorage residents t callee names dests expected
  let formals := callee.frame.formals
  let success := callee.successResults
  if let some test := test? then
    for owner in owners do
      if success.any (·.name == owner.formal) then
        problem (owner.site.token owner.formal) s!"bind '{owner.formal}' before this test and pass it with 'move' to recover it on success"
    for (key,n) in test.outputs do names := names.insert key n
    declareCallOutputs t callee formals (formals.map fun f => names.get! f.name)
  let start := (← get).locals.size
  let mut destinations := #[]
  let mut bound : Std.HashMap String String := {}
  let calls := (← get).calls
  let storage := fun (f : Source.Formal) =>
    calls.resultPlace ((f.type <|> callee.frame.resultType f.name).getD "word") fun n => names.getD n n
  if let some ds := dests then
    unless ds.size == success.length do
      problem t s!"{t.text} returns {success.length} results but the caller binds {ds.size}"
    for (f,d) in success.toArray.zip ds do
      let n ← d.locate (storage f).ty
      bound := bound.insert f.name n
      destinations := destinations.push n
  let env ← get
  let targets := destinations.toList
  -- In a loop, named forwarding can install results in fresh locals.
  -- An explicit tuple assignment stages its values before publication.
  let freshTuple := !env.singleVisit && env.recoveryLabel.isNone && env.retryLabel.isNone &&
    dests.any (fun ds => ds.all (· matches .forwarded _)) &&
    freshScalarTuple success targets (env.locals.size - start) (fun f => env.isScalar (storage f).ty)
  let reuse := if env.singleVisit then Callables.freshResults targets declared env.newlyDeclared
    else ⟨fun _ => freshTuple⟩
  let mut actuals := #[]
  let mut fresh := #[]
  for f in formals do
    if f.live then actuals := actuals.push (windows.getD f.name (names.get! f.name))
    else if test?.isSome then actuals := actuals.push (← resolveArgument (names.get! f.name))
    else
      let place := storage f
      let st ← get
      let dst := bound[f.name]?.filter fun n => place.direct ||
        (reuse.get n && st.types[n]?.any (calls.inlineResult place.ty))
      let tmp ← match dst with
        | some n => do
          if freshTuple then beginResult t.toSite n place.ty
          pure n
        | none => resultSlot t.toSite place.ty (scratch := dests.isNone)
      names := names.insert f.name tmp
      fresh := fresh.push (f,tmp)
      actuals := actuals.push tmp
  let failure := Std.HashSet.ofList ((callee.failureResults).map (·.name))
  -- At the call, keep only the temporaries the refusal exit returns.
  if owners.any (fun owner => !failure.contains owner.formal) then
    modify fun s => {s with closing := enclosing}
    for owner in owners do
      if failure.contains owner.formal then owner.dropOnRefusal
  -- Only a refusal from the call goes to the test. Keep the surrounding
  -- cleanup active for operands and unwind returned temporaries before branching.
  let edge ← match test? with
    | none => pure Core.Check.Continuation.propagate
    | some test => do
      let keep := (enclosing.head?.map (·.id)).getD 0
      pure (.branch test.accepted (← recoveryTarget ⟨test.refused,keep⟩))
  let refused := fresh.filter fun (f,_) => failure.contains f.name
  if !residents.rows.isEmpty then
    emit t.toSite ((← residents.operation t callee actuals.toList) ++ edge.words)
  else if refused.isEmpty then emitCall t.toSite t.text actuals.toList edge
  else
    let ok ← freshLabel
    let err ← freshLabel
    emitCall t.toSite t.text actuals.toList (.branch ok err)
    mark t.toSite err
    for (f,tmp) in refused do
      if let some dst := refusalBinding? bound[f.name]? then publishResult t.toSite dst tmp
      else emit t.toSite [refusalDiscard !windows.isEmpty,tmp]
    emitFailure t.toSite
    mark t.toSite ok
  unless owners.isEmpty do modify fun s => {s with closing := enclosing}
  if test?.isSome then return #[]
  publishSuccess t callee success names destinations expected

/-- A frame operand carries a textual place path. Recover an explicit
    byte projection before resolving the callee's input permissions. -/
private def operandProjection? (target : Token) (arg : CallOperand) : Compile (Option (String × Expr)) := do
  let name ← match arg with
    | .place p | .window p .. => pure p
    | .resident .. => return none
  unless name.contains '.' do return none
  let last :: rest := (name.splitOn ".").reverse | return none
  let base := String.intercalate "." rest.reverse
  let expr := Expr.field (.name {target with text := base}) {target with text := last}
  if (← byteProjection? expr).isSome then return some (name,expr)
  return none

/-- A frame call uses the callee's modes. Match explicit markers and
    indexed residents after expanding any forwarded positions. -/
def Evaluator.callOperands (eval : Evaluator) (target : Token) : Compile CallArguments := Observe.group do
  let mut args ← syntaxP (scopedCallOperands (← get).operand)
  let mut callee? := none
  let mut formals := #[]
  let projections ← args.filterMapM fun a => operandProjection? target a.value
  let buffers := (← get).bufferWindows
  let known ← lookupCall target
  if known.any (hasBufferInputs buffers) || !projections.isEmpty || hasResidentName (← get).cursor.fieldNames args ||
      args.any (fun a => a.mode?.isSome || a.label?.isSome || (a.value matches .resident ..)) then
    let some c := known | problem target "call modes, named operands and indexed edits require a visible signature"
    formals := c.frame.formals.toArray
    args ← frameResidents target args c buffers
    unless args.length == formals.size do problem target "supply every frame position for this call"
    callee? := some c
  let mut edits := args.foldl (fun n a => n + a.value.edits) 0
  let mut saved : WindowCaptures := {}
  let mut actuals := #[]
  let mut residents : Residents := {}
  for ⟨mode,arg,_⟩ in args do
    if let some mark := mode then
      let f := formals[actuals.size]!
      let declared := callee?.get!.mode f
      unless mark.text == declared.argument || mark.text == declared.parameter do
        problem mark s!"{target.text}.{f.name} does not accept '{mark.text}'"
    edits := edits - arg.edits
    let mut arg := arg
    if let .resident (.window root _ first count) := arg then
      if (← heldDescriptor? root).isSome then
        arg := .window (← eval.value root) first count
        if mayEdit root then saved := {}
    let actual ← match arg with
      | .place name | .window name .. => do
        if let some expr := projections.lookup name then
          let expected := formals[actuals.size]!.type
          let edit := (expected.bind (← get).calls.storageType?).any (·.isExclusiveView)
          eval.value (if edit then .unary {target with text := "edit"} expr else expr) none expected
        else pure name
      | .resident .. => pure ""
    match arg with
    | .place _ => actuals := actuals.push actual
    | .window _ first count =>
      let width := windowCount (.name (target.toSite.token actual)) actual count
      let (value,next) ← windowActual eval.coordinateInput actual first width (edits > 0) saved
      saved := next
      actuals := actuals.push value
    | .resident e =>
      let c := callee?.get!
      let f := formals[actuals.size]!
      let mode := c.mode f
      let (operand,mark) := inputOperand e
      let shared := mark == "&" && f.type.any (·.startsWith "ref<")
      let marker := if shared then "&" else mode.argument
      let selected := if shared then operand else e
      let sibling := (shared || ((e matches .window ..) && marker.isEmpty)) &&
        (formals.toList.zip args).any fun (other,input) => c.mode other == .edit && match input.value with
          | .resident row =>
            let (place,mode) := inputOperand row
            (!shared || mode != "&") && sharesResident selected place shared
          | _ => false
      if (mark == "&" && !sibling) || ((mode == .read || mode == .value) && (← get).isScalar (f.type.getD "word")) then
        let v ← eval.callInput target c f e operand mark (c.inputHint f)
        let v ← if mark.isEmpty then hold e v (edits > 0) else pure v
        actuals := actuals.push v
        if mayEdit e then saved := {}
        continue
      if let some view ← windowOperand? target c f marker selected eval.coordinateInput then
        actuals := actuals.push view
        if mayEdit e then saved := {}
        continue
      unless marker == "edit" || sibling do
        problem target s!"{f.name} must be an edit input to select a resident"
      let (next,bounds) ← residents.add eval.coordinateInput target c f selected marker (edits > 0) saved
      residents := next
      saved := bounds
      actuals := actuals.push f.name
  if residents.rows.isEmpty then return .places actuals.toList
  let c := callee?.get!
  let paths := actuals.toList.map (← get).path
  let names := Std.HashMap.ofList ((c.frame.formals.map (·.name)).zip paths)
  let outputs := c.successResults.map fun f => Destination.place (names.get! f.name)
  let places ← widenFrameInputs target.toSite c actuals.toList
  let c ← inferResultStorage residents target c names (some outputs.toArray) none
  declareCallOutputs target c c.frame.formals actuals.toList
  let bound ← places.mapM resolveArgument
  return .editor (← residents.operation target c bound)

end Expressions

end Vive.Surface.Frame
