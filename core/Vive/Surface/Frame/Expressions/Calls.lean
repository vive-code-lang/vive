-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallRole
import Vive.Surface.Frame.ResidentRows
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
  | .word n => do
    let s ← get
    if s.shapes.convertsToWord s.calls.storageType? ty then freshSlot ty else pure n
  | .bind token true => declare token ty
  | .forwarded token | .bind token false => bindLocal token ty

private def Destination.expectedType : Destination → Compile (Option String)
  | .temporary => pure none
  | .place name | .word name => placeType name
  | .bind t true => do return (← get).placeTypes.named[t.text]?
  | .forwarded t | .bind t false => do return (← nameType t.text) <|> (← get).placeTypes.named[t.text]?

private structure Residents where
  rows : Array ResidentRow := #[]
  windows : ResidentWindows := {}

/-- Split at each subscript. Fields before the first index belong to the
    root. Subsequent fields are relative to the selected element. -/
private partial def ResidentRow.path (arg : Expr) (steps : List (Expr × List String) := []) :
    Expr × List (Expr × List String) :=
  match fieldPath arg with
  | (.index root _ index, fields) => ResidentRow.path root ((index,fields) :: steps)
  | _ => (arg,steps)

private def ResidentRow.select (previous : Array ResidentRow) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String) : Compile (Array ResidentRow × Nat) := do
  let (base,steps) := ResidentRow.path arg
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

private partial def ResidentRow.coordinates (rs : Array ResidentRow) (r : ResidentRow) : List String :=
  r.index :: r.parent?.elim [] (fun i => ResidentRow.coordinates rs rs[i]!)

private def ResidentFrame.worker (frame : ResidentFrame) (t : Token) (callee : Callable)
    (inner? : Option String) : Compile String := do
  let args := frame.arguments
  let action := match inner? with
    | none => Source.Instruction.invoke ⟨t.text,Source.Call.parse args,.propagate⟩
    | some target => .text (["edit.call",target] ++ args ++ ["?"])
  let identity := frame.identity action.words
  let suffix := "call_" ++ toString (← get).helpers.size
  let moduleKey? := callEditorKey? (← get).calls t.text frame.element args frame.whole
  let worker ← internWorker .exchange suffix (identity := identity) (moduleKey? := moduleKey?) fun name parent => do
    let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
    let body := #[{site with content := action},{site with content := .text ["return","ok"]}]
    return Source.Declaration.worker site name.declaration (frame.signature callee) body
  return worker.target

private def Residents.operation (inputs : Residents) (t : Token) (callee : Callable)
    (actuals : List String) : Compile (List String) := do
  if !callee.preflightRefusal || (← get).localCalls.contains t.text then
    problem t "indexed edits require a logical procedure with no fresh outputs on refusal"
  let some plan := ResidentCall.layout? inputs.rows inputs.windows callee actuals
    | problem t "expected a selected resident"
  let mut target? := none
  for frame in plan.inner do target? := some (← ResidentFrame.worker frame t callee target?)
  let target ← ResidentFrame.worker plan.outer t callee target?
  return ["edit.call",target,plan.receiver.store,plan.receiver.index] ++ plan.state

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
  let (rows,i) ← ResidentRow.select inputs.rows eval t c f root mode
  let saved := if mayEdit root then {} else saved
  let .window _ _ first count := arg | return ({inputs with rows},saved)
  let parent := capturedParent root (ResidentRow.coordinates rows rows[i]!)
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

/-- Issue siblings together. Core can prove that two call windows are
    disjoint even when separate opens would both need exclusive access
    to their parent. This worker returns a loan of each exact argument. -/
private def siblingWorker (t : Token) (types : List String) : Compile String := do
  let key := "windows_" ++ "_".intercalate (types.map Identifier.component)
  let worker ← internWorker .exchange key (moduleKey? := some key) fun name parent => do
    let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
    let mut ins := #[]
    let mut outs := #[]
    let mut values := #[]
    let mut body := #[["locals","size:word"]]
    let mut cleanup := [["return","err"]]
    for (ty,i) in types.zipIdx do
      let src := s!"src{i}"
      let dst := s!"dst{i}"
      ins := ins.push (Source.Field.slot {name := src,type := some ty,live := true})
      outs := outs.push (Source.Field.slot {name := dst,type := some (ty ++ "@" ++ src),live := false})
      values := values.push dst
      body := body.push ["bytes.len","size",src]
      body := body.push ["bytes.window",dst,src,"0","size","else",s!"bad{i}"]
      cleanup := [s!"bad{i}:"] :: (if i == 0 then cleanup else ["drop",s!"dst{i-1}"] :: cleanup)
    let sig : Source.Signature := {entry := (ins ++ outs).toList,ok := ⟨true,values.toList⟩,err := ⟨true,[]⟩}
    let lines := body.push ["return","ok"] ++ cleanup.toArray
    return Source.Declaration.worker site name.declaration sig (lines.map fun ws => {site with content := .text ws})
  return worker.target

private def lendArguments (t : Token) (c : Callable) (names : Std.HashMap String String)
    (pending : Array (Source.Formal × String × String × String)) : Compile (Std.HashMap String String) := do
  if pending.isEmpty then return names
  let calls := (← get).calls
  let mut cuts : Std.HashMap String String := {}
  let mut siblings : Std.HashMap String (Array (Source.Formal × Core.Ty)) := {}
  for (f,src,lo,n) in pending do
    siblings := siblings.insert src #[]
    cuts := cuts.insert f.name s!"{src}[{lo},{n}]"
  for f in c.inputs do
    let src := names.get! f.name
    if siblings.contains src then
      if let some ty := (f.type.bind calls.storageType?).filter Core.Ty.isByteView then
        siblings := siblings.modify src (·.push (f,ty))
  let mut names := names
  for (f,src,lo,n) in pending do
    unless names.get! f.name == src do continue
    let group := siblings.get! src
    if group.size > 1 && group.any (·.2.isExclusiveView) then
      let types := group.toList.map (·.2.spelling)
      let target ← siblingWorker t types
      let slots ← types.mapM freshSlot
      let actuals := group.toList.map (fun (formal,_) => cuts.getD formal.name src)
      emitCall t.toSite target (actuals ++ slots) .propagate
      for (formal,_) in group, dst in slots do names := names.insert formal.name dst
      siblings := siblings.insert src #[]
      if names.get! f.name != src then continue
    let parent := (← placeType src).getD (f.type.getD "")
    let some (op,ty) := calls.argumentWindow? parent f | problem t s!"cannot open '{src}' for {f.name}"
    let dst ← freshSlot ty
    emit t.toSite [op,dst,src,lo,n,"?"]
    names := names.insert f.name dst
  return names

private structure SuppliedInputs where
  names : Std.HashMap String String
  windows : Std.HashMap String String
  residents : Residents
  owners : Array TemporaryOwner
  cuts : WindowCaptures

private def Evaluator.captureInputs (eval : Evaluator) (t : Token) (callee : Callable)
    (args : Array Expr) (hints : Std.HashMap String String)
    (separate : Bool) (complete := false)
    (captures? : Option WindowCaptures := none) : Compile SuppliedInputs := Observe.group do
  let mut owners : Array TemporaryOwner := #[]
  let mut residents : Residents := {}
  let mut names : Std.HashMap String String := {}
  let mut windows : Std.HashMap String String := {}
  let mut pending := #[]
  let mut views : Callables.ViewReads := {}
  let mut saved := captures?.getD {}
  let last ← lastInputEdit args id
  -- A later worker can edit a cut. Capture it once for the whole group.
  let lastCut := if captures?.isSome then args.size else last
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
    -- An unspecified physical input lends storage, including writeback.
    if complete && callee.mode f == .frame then
      if let .name n := a then
        names := names.insert f.name (← resolve n.text)
        continue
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
      let (next,bounds) ← residents.add eval.coordinateInput t callee f arg mode (i < lastCut) saved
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
        eval.valuePlace (if mode == "edit" then .unary (a.site.token "edit") root else root)
      else if let some path ← sharedSequence? root (f.type.getD "") eval.coordinateInput then pure path else do
        let place ← resolvePlace (site.token "[") root
        captureUse place.root (callee.mode f)
        pure (String.intercalate "." (place.root :: place.fields))
      if mayEdit root then saved := {}
      let receiver := if projected then .name (root.site.token name) else root
      let width := windowCount receiver name count
      let (lo,n,next) ← windowCoordinates eval.coordinateInput name first width (i < lastCut) saved
      saved := next
      names := names.insert f.name name
      if separate then pending := pending.push (f,name,lo,n)
      else windows := windows.insert f.name s!"{name}[{lo},{n}]"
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
    let copyWord ← if complete || callee.logical || f.byValue || !mode.isEmpty then pure false
      else match f.type with
        | some ty => pure (ty == "word")
        | none => pure ((← placeType v).all fun ty => ty.isEmpty || ty == "word")
    let mut snap? := none
    if mode.isEmpty && i < last && (f.byValue || !(← get).calls.parameters.isEmpty) then
      if let some ty ← placeType v then
        if (f.byValue && !(← get).isScalar ty) || (← get).calls.abstractInput ty then
          let edits ← changes.elim (InputEdits.collect (← get).path (editedOperands none) args) pure
          changes := some edits
          if edits.changesAfter i v then snap? := some ty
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
  names ← lendArguments t callee names pending
  return {names,windows,residents,owners,cuts := saved}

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
    let s ← get
    if let some (ty,conversion) ← callee.resultConversion? s.shapes s.calls.storageType? placeType result dst expected then
      let out ← dst.elim (freshSlot ty) pure
      match conversion with
      | .integer r => readInteger t.toSite out result r
      | .boolWord => emit t.toSite ["bool-word",out,result]
      | .requiresCast actual => conversionError t out ty s!"'{t.text}' returns {actual}"
      return #[out]
  if destinations.isEmpty then return published
  for (src,dst) in published.zip destinations do publishResult t.toSite dst src
  return destinations

/-- Physical slots after evaluating the inputs and substituting loan origins.
    Computed owners still unwind on any refusal before entry. -/
structure PreparedCall extends SuppliedInputs where
  callee : Callable
  success : List Source.Formal
  actuals : Array String
  fresh : Array (Source.Formal × String)
  bound : Std.HashMap String String
  destinations : Array String

def PreparedCall.captures (c : PreparedCall) := c.cuts

def Evaluator.prepareCall (eval : Evaluator) (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none)
    (test? : Option TestedCall := none)
    (captures? : Option WindowCaptures := none) (separate := captures?.isNone) : Compile PreparedCall := do
  let ⟨t,_,callee⟩ := call
  let args ← call.operands
  let hints ← if !callee.typeParams.isEmpty then do
    let results ← match dests with
      | some ds => ds.toList.mapM Destination.expectedType
      | none => pure [expected]
    (operandHints (← get) (bindingHint true)).nestedHints callee args.toList results
  else pure {}
  -- A result may borrow a later input, so evaluate all supplied actuals
  -- before allocating vacant result storage and substituting loan origins.
  let declared := (← get).newlyDeclared
  let ⟨places,windows,residents,owners,cuts⟩ ← eval.captureInputs t callee args hints separate (captures? := captures?)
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
      let dst := bound[f.name]?.filter fun n =>
        let target := st.shapes.placeType? st.types n
        place.directTo callee st.shapes target || (reuse.get n && target.any (calls.inlineResult place.ty))
      let tmp ← match dst with
        | some n => do
          if freshTuple then beginResult t.toSite n place.ty
          pure n
        | none => resultSlot t.toSite place.ty (scratch := dests.isNone)
      names := names.insert f.name tmp
      fresh := fresh.push (f,tmp)
      actuals := actuals.push tmp
  return {names,windows,residents,owners,cuts,callee,success,actuals,fresh,bound,destinations}

def PreparedCall.enter (p : PreparedCall) (t : Token) (edge : Core.Check.Continuation) : Compile Unit := do
  if p.residents.rows.isEmpty then emitCall t.toSite t.text p.actuals.toList edge
  else emit t.toSite ((← p.residents.operation t p.callee p.actuals.toList) ++ edge.words)

def PreparedCall.workerFrame (p : PreparedCall) (t : Token) : Compile (String × List (Source.Formal × String)) := do
  unless p.residents.rows.isEmpty do
    problem t "pass an incoming view to a parallel worker"
  Frame.workerFrame t.toSite t.text p.callee p.actuals.toList

def PreparedCall.worker (call : PreparedCall) (t : Token) : Compile (List String) := do
  unless call.windows.isEmpty do problem t "pass an incoming view to a parallel worker"
  return workerWords (← call.workerFrame t)

/-- A returned take is already in the original input slot. -/
def PreparedCall.fields (p : PreparedCall) (ok : Bool) : List (String × String) :=
  (if ok then p.success else p.callee.failureResults).map fun f => (f.name, p.names.get! f.name)

def PreparedCall.unstarted (p : PreparedCall) : Compile Unit := do
  for owner in p.owners.reverse do emit owner.site ["drop", owner.place]

def Evaluator.lowerCall (eval : Evaluator) (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none)
    (test? : Option TestedCall := none) : Compile (Array String) := do
  let enclosing := (← get).closing
  let separate := test?.isSome || !call.callee.retainsOnRefusal
  let prepared ← eval.prepareCall call dests expected test? (separate := separate)
  let ⟨⟨names,windows,_,owners,_⟩,callee,success,_,fresh,bound,destinations⟩ := prepared
  let t := call.target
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
  if refused.isEmpty then prepared.enter t edge
  else
    let ok ← freshLabel
    let err ← freshLabel
    prepared.enter t (.branch ok err)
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

/-- An opaque or grouped Core frame has no expanded input roles.
    Its operands are places and optional window coordinates. -/
private def Evaluator.opaqueFrame (eval : Evaluator) (target : Token) (args : List FrameActual) : Compile CallArguments := do
  let mut edits := args.foldl (fun n a => n + a.value.edits) 0
  let mut saved : WindowCaptures := {}
  let mut actuals := #[]
  for ⟨_,arg,_⟩ in args do
    edits := edits - arg.edits
    match arg with
    | .place n => actuals := actuals.push n
    | .window root first count =>
      let width := windowCount (.name (target.toSite.token root)) root count
      let (lo,n,next) ← windowCoordinates eval.coordinateInput root first width (edits > 0) saved
      saved := next
      actuals := actuals.push s!"{root}[{lo},{n}]"
    | .resident _ => problem target "computed arguments require an expanded signature"
  return .places actuals.toList

def Evaluator.callOperands (eval : Evaluator) (target : Token) : Compile CallArguments := do
  let args ← syntaxP (scopedCallOperands (← get).operand)
  let known ← lookupCall target
  let buffers := (← get).bufferWindows
  let projections ← args.filterMapM fun a => operandProjection? target a.value
  let selected := !projections.isEmpty || hasResidentName (← get).cursor.fieldNames args ||
    args.any (fun a => a.mode?.isSome || a.label?.isSome || (a.value matches .resident ..))
  let some c := known | do
    if selected then problem target "call modes, named operands and indexed edits require a visible signature"
    return ← Observe.group (eval.opaqueFrame target args)
  let separate := (← peek).text != "?" || !c.retainsOnRefusal
  let window := args.any fun a => (a.value matches .window ..) && (separate || a.value.edits != 0)
  unless selected || bindsFrameInputs buffers args c ||
      (window && c.frame.entry.length == c.frame.formals.length) do
    return ← Observe.group (eval.opaqueFrame target args)
  let args ← frameResidents target args c buffers
  let formals := c.frame.formals
  unless args.length == formals.length do problem target "supply every frame position for this call"
  for a in args, f in formals do
    if let some mark := a.mode? then
      let declared := c.mode f
      unless mark.text == declared.argument || mark.text == declared.parameter do
        problem mark s!"{target.text}.{f.name} does not accept '{mark.text}'"
  if projections.isEmpty && args.all (fun a => a.value matches .place _) then
    return ← eval.opaqueFrame target args
  let mut inputs := #[]
  let mut outputs := #[]
  for ⟨_,arg,_⟩ in args, f in formals do
    if f.live then
      let parent? := match arg with
        | .place n | .window n .. => projections.lookup n
        | .resident .. => none
      inputs := inputs.push (c.frameInput target.toSite f arg parent?)
    else
      let .place n := arg | problem target s!"{f.name} requires a vacant place"
      outputs := outputs.push (f.name,n)
  let ⟨places,windows,residents,_,_⟩ ← eval.captureInputs target c inputs {} separate true
  let names := outputs.foldl (fun m (k,v) => m.insert k v) places
  let actuals := formals.map fun f => windows.getD f.name (names.get! f.name)
  if residents.rows.isEmpty then return .places actuals
  let dests := c.successResults.map fun f => Destination.place (names.get! f.name)
  let c ← inferResultStorage residents target c names (some dests.toArray) none
  declareCallOutputs target c formals actuals
  let bound ← actuals.mapM resolveArgument
  return .editor (← residents.operation target c bound)

end Expressions

end Vive.Surface.Frame
