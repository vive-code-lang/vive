-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Surface.Frame.CallScope.Siblings
import Vive.Surface.Frame.Closure.Environment
import Vive.Surface.Frame.ResidentRows
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.Expressions.Selection
import Vive.Source.Procedure
import Vive.Surface.Spelling

/-! Bind call operands to live input slots and publish results on the selected exit. -/

namespace Vive.Surface.Frame

private def CallOperand.edits : CallOperand → Bool
  | .place _ => false
  | .window _ a b => mayEdit a || mayEdit b
  | .resident e => mayEdit e

namespace Expressions

/-- Check the argument against the resolved contract before lowering it to a slot.
    A caller may need to change both its own declaration and the call. -/
private def callInputPlace? (t : Token) (callee : Callable) (f : Source.Formal)
    (site : Site) (arg : Expr) (mode : String) : Compile (Option (Token × List String)) := do
  let contract := callee.mode f
  let loan := mode == "&" &&
    (contract.argument.isEmpty || (contract.argument == "edit" && f.type.any (← get).calls.reborrows))
  let marker := if !callee.logical || loan then mode else contract.argument
  if arg matches .window .. then
    let v := (← get).inputViews
    if (marker == "edit" || (f.type.bind v.calls.storageType?).any Core.Ty.isExclusiveView) &&
        (v.childWindow? (wireSource arg)).isSome && !f.type.any v.child then
      return ← reject site (" " ++ childEditHint (f.type.any v.slice))
  if marker.isEmpty && mode.isEmpty then
    if contract == .read && (arg matches .field ..) then
      if let some (n,keys) := placePath arg then
        let st ← get
        let path := st.path (".".intercalate (n.text :: keys))
        if st.calls.aggregatePlace st.shapes st.types st.logical.readOnly callee f path then return some (n,keys)
    return none
  -- An indexed loan evaluates its subscripts as a regular borrow expression.
  if marker == "&" && mode == marker && arg.isIndexed then return none
  let place := placePath (if arg matches .window .. then wireSource arg else arg)
  let reason ← match place with
    | some (n,_) =>
      if marker.isEmpty || marker == "&" then pure none
      else readOnlyReason? (← resolveOperand n) (marker == "move")
    | none => pure none
  if mode == marker && reason.isNone && place.isSome then return place
  let names := (← get).cursor.fieldNames
  let hint := if marker.isEmpty then s!" Remove '{mode}' from the argument."
    else match place with
      | some (n,fields) => if mode == marker then "" else if arg matches .window .. then
          s!" Prefix the window with '{marker}'."
        else
          let named := names.toList.findSome? fun (alias,path) => do
            guard (path.items.isEmpty && "#" ++ path.root == n.text)
            return alias :: (← (path.fields.map Token.text).isPrefixOf? fields)
          let path := ".".intercalate (named.getD (n.text :: fields))
          s!" Pass '{marker} {Surface.spellPlace path}'."
      | none => s!" Bind the argument to a local place and pass it with '{marker}'."
  let start := if mode.isEmpty then place.elim site (·.1.toSite) else site
  reject start (reason.elim "" (" " ++ ·) ++ hint)
where
  reject (site : Site) (hint : String) : Compile (Option (Token × List String)) := do
    let role := (callee.mode f).parameter
    let declared := if role.isEmpty then "" else role ++ " "
    let names := (← get).calls.nominalsAt t.toSite
    let formal := declared ++ f.name ++ f.type.elim "" (fun ty => ":" ++ names.visible ty)
    syntaxP <| Surface.parseError (site.token "") "S_CALL"
      s!"'{t.tagName}' declares '{formal}' at {← declarationSite callee.origin}.{hint}"

private def Destination.locate (d : Destination) (ty : String) : Compile String :=
  match d with
  | .temporary => freshSlot ty
  | .place n => pure n
  | .bind token true => declare token ty
  | .bind token false => writablePlace token

private def Destination.expectedType : Destination → Compile (Option String)
  | .temporary => pure none
  | .place name => placeType name
  | .bind t true => do return (← get).resultHint? t.text
  | .bind t false => nameType t.text

private structure Residents where
  rows : Array ResidentRow := #[]
  windows : ResidentWindows := {}
  child? : Option ChildCall := none
  separate : Bool := false

private def Residents.isEmpty (r : Residents) := r.rows.isEmpty && r.child?.isNone

/-- Split at each subscript. Fields before the first index belong to the
    root. Subsequent fields are relative to the selected element. -/
private partial def ResidentRow.path (arg : Expr) (steps : List (Expr × List String) := []) :
    Expr × List (Expr × List String) :=
  match fieldPath arg with
  | (.index root _ index, fields) => ResidentRow.path root ((index,fields) :: steps)
  | _ => (arg,steps)

def saveIndex (site : Site) (src : String) : Compile String := do
  if (← get).logical.readOnly.contains src then return src
  captureWord site src

private def ResidentRow.select (previous : Array ResidentRow) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String) (pin : Bool) : Compile (Array ResidentRow × Nat) := do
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
      let saved ← if pin then captureWord index.site value else saveIndex index.site value
      rs := rs.push {parent?,store,ty,coordinate := coord,index := saved,elem}
      parent? := some (rs.size - 1)
    path := fields
  let some i := parent? | problem t "expected an indexed place"
  return (rs.modify i (fun r => {r with paths := (f.name,path) :: r.paths}),i)

private partial def ResidentRow.coordinates (rs : Array ResidentRow) (r : ResidentRow) : Array String :=
  (r.parent?.elim #[] fun i => ResidentRow.coordinates rs rs[i]!).push r.index

/-- Issue siblings together. Core can prove that two call windows are
    disjoint even when separate opens would both need exclusive access
    to their parent. This worker returns a loan of each exact argument. -/
private def siblingWorker (t : Token) (types : List String) : Compile String := do
  let key := Sibling.key types
  let worker ← internWorker .exchange key fun name parent => do
    let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
    let body := (Array.range types.length).map fun i => ["borrow.place",s!"dst{i}",s!"src{i}"]
    let lines := body.push ["return","ok"]
    return Source.Declaration.worker site name.declaration (Sibling.frame types) (lines.map fun ws => {site with content := .text ws})
  return worker.target

private def ResidentFrame.worker (frame : ResidentFrame) (t : Token) (callee : Callable)
    (inner? : Option String) : Compile String := do
  let stages ← frame.grants.mapM fun (types,args) => do
    return Source.Instruction.invoke ⟨← siblingWorker t types,Source.Call.parse args,.propagate⟩
  let args := frame.arguments
  let action := match inner? with
    | none => Source.Instruction.invoke ⟨t.text,Source.Call.parse args,.propagate⟩
    | some target => .text (["edit.call",target] ++ args ++ ["?"])
  let actions := stages.push action
  let suffix := "call_" ++ toString (← get).helpers.size
  let worker ← internWorker .exchange suffix (identity := frame.identity) (shared := frame.shared) fun name parent => do
    let site : Source.Line := ⟨t.line,.text [],parent.file,t.column⟩
    let mut body := #[]
    unless frame.locals.isEmpty do
      let names := frame.locals.toList.map fun (name,ty) => name ++ ":" ++ ty
      body := body.push {site with content := .text ("locals" :: names)}
    for content in actions.push (.text ["return","ok"]) do
      body := body.push {site with content}
    let sig := frame.signature callee
    let d := Source.Declaration.worker site name.declaration sig body
    if parent.slotLabels.isEmpty || !sig.entry.any (· matches .group _) then return d
    -- The worker inherits the operands of the groups it forwards.
    let labels := SourceSlots.protectedLabels.filter parent.slotLabels.contains
    return {d with sourceSlots := labels}
  return worker.target

private def Residents.operation (inputs : Residents) (t : Token) (callee : Callable)
    (actuals : List String) : Compile (List String) := do
  let t := {t with text := callee.applied t.text}
  let (t,callee,actuals) := match ← lexicalWorker? t.text with
    | none => (t,callee,actuals)
    | some fn => ({t with text := fn.target},{callee with frame := fn.frame},actuals ++ fn.actuals.map Prod.fst)
  let st ← get
  if let some child := inputs.child? then
    unless inputs.rows.isEmpty && callee.preflightRefusal do
      problem t "child windows cannot be combined with a resident edit or fresh outputs on refusal"
    let (op,arity,cuts) := child.layout
    let state := actuals.drop arity
    if !st.outer.isEmpty && state.any (Source.hasMarker · '%') then st.captureCall callee arity state
    -- A cut denotes an input value even when the worker edits the same place.
    let cuts ← cuts.mapM fun src =>
      if src.toNat?.isNone && (state.contains src || st.calls.groupCoordinate st.signature.entry st.outer state src) then
        captureWord t.toSite src else pure src
    return ← handlerCall t.toSite op t.text actuals.head! (cuts ++ state) (childReads op callee)
  unless callee.preflightRefusal do problem t "indexed edits cannot supply fresh outputs on refusal"
  let some (callee,plan) := ResidentCall.layout? inputs.rows inputs.windows st.shapes st.path
      st.calls st.signature t.text callee actuals
    | problem t "expected a selected resident"
  if inputs.separate then
    for (a,n,stop) in plan.limits inputs.windows do
      let bound ← if a == "0" then pure n else arithmetic (t.toSite.token "+%") a n
      emit t.toSite ["le",bound,stop,"?"]
  if !st.outer.isEmpty && plan.state.any (Source.hasMarker · '%') then
    st.captureCall {callee with frame := plan.outer.signature callee} 1 plan.state
  let mut target? := none
  for frame in plan.inner do target? := some (← ResidentFrame.worker frame t callee target?)
  let target ← ResidentFrame.worker plan.outer t callee target?
  handlerCall t.toSite "edit.call" target plan.receiver.store (plan.receiver.index :: plan.state) plan.outer.reads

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
    if let some ty := (← placeType name) <|> immediateType? name then
      let mut kind := ty
      if residents.child?.isSome && f.type.any (← get).inputViews.child then
        if let some (.buf elem) := (← get).calls.storageType? ty then
          kind := (Core.Ty.named "mutslice" [elem]).spelling
      evidence := evidence.push (f,kind)
  if let some ds := dests then
    for (f,d) in c.successResults.toArray.zip ds do
      if let some ty ← d.expectedType then evidence := evidence.push (f,ty)
  match (← get).calls.inferExpression c evidence expected with
  | .ok resolved => pure resolved
  | .error why => problem t s!"{t.tagName}: {why}"

private def Residents.add (inputs : Residents) (eval : Expr → Compile String)
    (t : Token) (c : Callable) (f : Source.Formal) (arg : Expr) (mode : String)
    (later : Bool) (saved : WindowCaptures) (projection? : Option (Expr × Core.Ty)) : Compile (Residents × WindowCaptures) := do
  let root := residentRoot arg
  -- A call in the path, cut or later operands can pass even a read-only index.
  let pin := later || mayEdit arg
  let (rows,i) ← ResidentRow.select inputs.rows eval t c f ((projection?.map Prod.fst).getD root) mode pin
  let saved := if mayEdit root then {} else saved
  let packed ← if let some (_,layout) := projection? then do
    let source := Core.Ty.bytesOf (mode == "edit") layout.packedFormat?
    if let some ty := f.type.bind (← get).calls.storageType? then
      unless source.lendsView ty do problem t s!"expected {ty.spelling}, found {source.spelling}"
    pure layout.packedFormat?
  else if arg matches .window .. then cellFormat? (← fieldType? root) else pure none
  let .window _ _ first count := arg | return ({inputs with rows},saved)
  let parent := capturedParent (← get) (ResidentRow.coordinates rows rows[i]!) root
  let width := windowCount parent "" count true
  let stride := packed.elim 1 (·.layout.bytes)
  let (from_,n,next) ← windowBounds eval first width later saved stride
  return ({inputs with rows,windows := inputs.windows.add f.name from_ n arg},next)

private def inputOperand (a : Expr) : Expr × String :=
  match a with
  | .unary op e => if ["edit","move","&"].contains op.text then (e,op.text) else (a,"")
  | _ => (a,"")

/-- Expression calls and explicit frames acquire the same loan at the
    operand's position, before any subsequent operand runs. -/
private def Evaluator.callInput (eval : Evaluator) (t : Token) (callee : Callable) (f : Source.Formal)
    (a arg : Expr) (mode : String) (hint grant : Option String) (projection? : Option (Expr × Core.Ty)) :
    Compile String := do
  if let some (parent,ty) := projection? then
    discard <| callInputPlace? t callee f a.site (ResidentRow.path parent).1 mode
    return ← eval.readByteView a parent ty none hint
  if let some (n,fields) ← callInputPlace? t callee f a.site arg mode then
    if mode == "&" then
      let refType := f.type.filter (← get).calls.reborrows
      let expected ← if callee.typeParams.isEmpty then refType.mapM freshSlot else pure none
      let place ← resolvePlace n arg
      checkImportedPlace (fun _ => arg.site) t.tagName callee f.name place.root
      return ← place.borrow n expected
    return ← resolveOperand (projectedToken n fields)
  if grant.isSome then return ← eval.value a grant
  let s ← get
  let (ty,expected) ← (operandContext s).inputReceiver callee a f hint
  -- A generic slice supplies its loan form even when its element
  -- type must still be inferred from the selected field.
  if ty.isNone then
    if let some path ← sharedSequence? a (fun c => f.type.bind (c.formalType? callee)) eval.coordinateInput then return path
  eval.input a ty expected

private def protect (owner : TemporaryOwner) : Compile Unit :=
  closeOnExit owner.site owner.words owner.onSuccess

private def frameArguments (fields : List α) (role : α → String)
    (names : Std.HashMap String String) (windows : Extents) := fields.map fun field =>
  let key := role field
  let src := names.get! key
  (windows[key]?).elim src (·.actual src)

/-- Index by role position so two workers may use the same formal names. -/
def lendArguments (t : Token) (slots : List (Source.Formal × String))
    (window? : Nat → Source.Formal → Option Sibling.Window)
    (mode : WindowEntry := .grant) : Compile (Array String) := do
  let calls := (← get).calls
  let issue (loans args : List String) := do
    let target ← siblingWorker t loans
    let slots ← loans.mapM freshSlot
    emitCall t.toSite target (args ++ slots) .propagate
    return slots
  let single (f : Source.Formal) (src : String) (w : Sibling.Window) := do
    let parent := (← placeType src).getD (f.type.getD "")
    let some (op,ty) := calls.argumentWindow? parent f | problem t s!"cannot open '{src}' for {f.name}"
    let dst ← freshSlot ty
    emit t.toSite [op,dst,src,w.start,w.count,"?"]
    return dst
  calls.lend slots window? mode (← get).path placeType issue single

/-- Check before transferring inputs when refusal has its own continuation.
    Otherwise the adapter performs the checks. A wrapped end is below its start. -/
private def ChildCall.prepare (site : Site) (parent : String) (cuts : Array ChildCut)
    (separate : Bool) : Compile ChildCall := do
  if let some cut := cuts[1]?.bind (cuts[0]!.split? ·) then return .split cut
  if separate then
    let size ← freshWord
    emit site (Core.FieldProjection.words size parent ["len"])
    for ⟨lo,limit,kind⟩ in cuts do
      if kind != .count then
        emit site ["le",limit,size,"?"]
      else
        emit site ["le",lo,size,"?"]
        let room ← arithmetic (site.token "-%") size lo
        emit site ["le",limit,room,"?"]
  let ⟨a,n,left⟩ := cuts[0]!
  let some (ChildCut.mk c m right) := cuts[1]? | return .window a n
  let b ← if left == .count then arithmetic (site.token "+%") a n else pure n
  let d ← if right == .count then arithmetic (site.token "+%") c m else pure m
  if separate then
    let pass ← freshLabel
    let other ← freshLabel
    emit site ["le",b,c,"->",pass,other]
    mark site other
    emit site ["le",d,a,"?"]
    mark site pass
  return .ranges a b c d

private def ArrayWindow.linked (w : ArrayWindow) (site : Site) (eval : Expr → Compile String)
    (row : Sibling.Row) (held : Sibling.Rows) (edit : Bool) (dst hint : Option String) :
    Compile (String × Sibling.Rows) := do
  let coord (j : Nat) := do
    let some step := w.path.steps[j]? | problem (site.token "[") "missing projected coordinate"
    eval step.index
  row.lend (← get).path held edit coord (saveIndex site) fun j parent? pos write => do
    let base := parent?.elim w.path.base fun name => Expr.name (site.token name)
    let path := {w.path with base, steps := w.path.steps.extract j (j+1)}
    if let some next := w.path.steps[j+1]? then
      let some elem := (← get).calls.storageType? next.elem | problem (site.token "[") "missing element type"
      return ← (ArrayWindow.mk path elem).openView site (fun _ => pure pos) write none none
    (ArrayWindow.mk path w.elem).openView site (fun _ => pure pos) write dst hint

abbrev WorkerCaptures := WorkerWindows String String

private structure SuppliedInputs where
  names : Std.HashMap String String
  windows : Extents
  residents : Residents
  owners : Array TemporaryOwner
  cuts : WorkerCaptures

private inductive InputForm where
  | expression | frame | primitive

/-- A primitive's synthetic word parameters order reads in the caller.
    They do not pass the place to another procedure, even when a later
    operand requires a snapshot. Loans and transfers still use places. -/
private def InputForm.requiresOrigin (form : InputForm) (f : Source.Formal) (snapshot : Bool) : Bool :=
  match form with
  | .primitive => !f.byValue || f.type != some "word"
  | .expression | .frame => snapshot || f.brand.isNone

private def Evaluator.captureInputs (eval : Evaluator) (form : InputForm) (t : Token) (callee : Callable)
    (args : Array Expr) (hints : Std.HashMap String String) (separate : Bool)
    (captures? : Option WorkerCaptures := none) : Compile SuppliedInputs := do
  let complete := form matches .frame
  let enclosing := (← get).closing
  let mut inputs : InputOwners := {since := (← get).lastClose}
  let mut residents : Residents := {}
  let mut children : Array ChildCut := #[]
  let mut names : Std.HashMap String String := {}
  let mut windows : Extents := {}
  let mut reads : Callables.InputReads := {}
  let shared := captures?.getD {}
  -- A path captured across operands needs only the two name maps.
  let pathOf := fun (s : State) => Frame.placePath s.bindings s.projections
  let place := pathOf (← get)
  let mut rows ← shared.rows place args byteProjection?
  let mut views := shared.fields
  let peers := Core.deferredIndex fun _ => args.filter (· matches .unary {text := "edit", ..} _)
  let mut editors : Option (Array Expr) := none
  let mut scan := captures?.isNone && args.size > 1
  let mut saved := shared.cuts
  let s ← get
  let captures := (s.localCalls[t.text]?.map (·.actuals)).getD []
  let grants := if complete && !callee.logical then {} else
    InputEdits.editSlots s.path args captures
  let last ← lastEditM args editsInput
  -- A later worker can edit a cut. Capture it once for the whole group.
  let lastCut := if captures?.isSome then args.size else last
  let physical := !complete && !callee.logical
  let masks := Core.deferredIndex fun _ => callee.forwarded
  let transfers := fun (f : Source.Formal) => physical &&
    !(callee.frame.ok.inheritEntry && callee.frame.err.inheritEntry) &&
    (masks.get.get f.name).any (fun (yes,no) => !yes || !no)
  let mut changes : Option InputEdits := none
  for h : i in [:args.size], f in callee.inputs do
    inputs := inputs.advance (← get).closing f.name
    -- Finish the physical input checks before descending into an expression.
    -- A nested call would otherwise keep each check on the stack.
    let input := args[i]
    let (a,arg,mode,bits,typed?) ←
      if input matches .name .. | .field .. | .index .. | .window .. | .unary .. then do
        let mut a := input
        if let .window root site first count := a then
          if let some selected := Callables.selectedWindow? root then
            a := .window selected site first count
        if let some producer := producer? a then
          a ← eval.selectProducer a producer
          -- The temporary denotes the result. Calling the producer may have
          -- changed a cut captured by an earlier window argument.
          saved := {}
        let sourceViews := (← get).inputViews
        a := (sourceViews.cut? f.type a <|> sourceViews.valuePlace? callee complete f a).getD a
        let (arg,mode) := inputOperand a
        if physical && (mode == "edit" || mode == "move") then
          let required := if transfers f then "move" else "edit"
          unless mode == required do
            problem (a.site.token mode) s!"{t.tagName}: use '{required}' to pass storage to '{f.name}'"
        -- A bare physical place lends storage. An immediate needs no snapshot.
        if complete then
          if let .name n := a then
            if callee.mode f == .frame || immediateWord n.text then
              let place ← resolveOperand n
              unless (← get).outer.isEmpty do captureUse place (callee.captureMode f)
              names := names.insert f.name place
              continue
        let bits := (← bitField? bindingType a).isSome
        let range := if bits then none else some arg
        let source := residentRoot arg
        let row := source.isIndexed
        let cut := range matches some (.window ..)
        let typed? ← byteProjection? (if cut then source else a)
        if row || cut then
          let selectedRow := row && (cut || typed?.isSome)
          let mut exchange := false
          if selectedRow && args.size > 1 then
            let edits ← editors.elim (residentEdits peers.get byteProjection?) pure
            editors := some edits
            exchange := edits.any (sharesResident place arg · true)
          let whole := !cut && typed?.isSome
          let selected ← if selectedRow && !exchange then
            indexedPath? ((typed?.map Prod.fst).getD source)
            else pure none
          let array? ← selected.bindM IndexedPath.arrayWindow?
          let mut opened? := none
          if array?.isSome || (!row && typed?.isSome) then
            let site := arg.site
            let edits := mayEdit arg
            if scan then
              views := WorkerField.edits place args
              scan := false
            let shared? ← if whole then pure none else WorkerField.index? place views arg (pure typed?) byteProjection?
            discard <| callInputPlace? t callee f site (array?.elim arg (·.path.base)) mode
            let write := mode == "edit" || shared?.isSome
            let prior := (shared?.bind (views[·]?)).bind WorkerField.view?
            let view ← if let some src := prior then pure src
            else if let some w := array? then do
              let dst? ← typed?.mapM fun (_,layout) => freshSlot (Core.Ty.bytesOf write layout.packedFormat?).spelling
              let pin := i < lastCut || edits
              if let some link := WorkerField.row? place views arg args rows captures?.isSome shared?.isSome pin then
                let link ← if link.pin && !edits && !link.grouped then do
                    let xs ← changes.elim (InputEdits.collect (← get).path (editedOperands none) args) pure
                    changes := some xs
                    pure (link.after xs i)
                  else pure link
                let (v,held) ← w.linked site eval.coordinateInput link rows write dst? f.type
                rows := held
                pure v
              else w.openView site eval.coordinateInput write dst? f.type
            else eval.valuePlace (if write then .unary (a.site.token "edit") source else source)
            if let some j := shared? then views := views.modify j (·.remember place view rows)
            let entire := match arg with
              | .window _ _ first count => typed?.isNone && Callables.entireWindow first count
              | _ => true
            if entire then
              if edits then saved := {}
              names := names.insert f.name view
              continue
            opened? := some view
          if row && (!whole || exchange) && opened?.isNone then
            let shared := mode == "&" && f.type.any (← get).calls.reborrows
            let sibling := (shared || (mode.isEmpty && cut)) &&
              peers.get.any (editsResident place arg shared)
            if mode == "edit" || whole || sibling then
              let (next,bounds) ← residents.add eval.coordinateInput t callee f arg mode (i < lastCut) saved typed?
              residents := next
              saved := bounds
              names := names.insert f.name f.name
              continue
          if let some cut@(.window root site first count) := range then
            unless mode.isEmpty || mode == "edit" do
              problem (site.token "[") "expected a window argument with offset and count"
            if opened?.isNone then discard <| callInputPlace? t callee f a.site cut mode
            let projected ← if opened?.isSome || (root matches .window ..) then pure true
              else Option.isSome <$> heldDescriptor? root
            let name ← if let some src := opened? then pure src
            else if projected then eval.valuePlace (if mode == "edit" then .unary (a.site.token "edit") root else root)
            else if let some path ← sharedSequence? root (fun c => f.type.bind (c.formalType? callee)) eval.coordinateInput selected true then pure path else do
              let place ← resolvePlace (site.token "[") root
              captureUse place.root (callee.mode f)
              pure place.path
            if mayEdit root then saved := {}
            let receiver := if projected then .name (root.site.token name) else root
            let width := windowCount receiver name count
            let child := (← get).inputViews.child
            let isChild := f.type.any child
            let endpoint := isChild && width.windowEnd?.isSome && callee.inputs[1]?.any (fun x => x.type.any child)
            let stride := (← cellFormat? (← placeType name)).elim 1 (·.layout.bytes)
            let (lo,n,next) ← windowBounds eval.coordinateInput first width (i < lastCut) saved stride endpoint
            saved := next
            names := names.insert f.name name
            if isChild then
              unless i == children.size && i < 2 do
                problem t "supply one or two leading child windows together"
              if i == 1 && name != names.get! callee.inputs.head!.name then
                problem t "both mutable windows must come from the same buffer or child"
              children := children.push ⟨lo,n,ChildLimit.select count endpoint (i < lastCut)⟩
            else
              windows := windows.insert f.name ⟨lo,n,a⟩
              let s ← get
              reads := reads.add s.calls s.shapes callee f s.types name i (window := true)
            continue
        pure (a,arg,mode,bits,typed?)
      else pure (input,input,"",false,none)
    saved ← InputEdits.survivingCuts (← get).path (editedOperands none) a saved
    let prior ← get
    let path := pathOf prior
    let calls := prior.calls
    let observedTypes := prior.observed.map fun _ => prior.types
    let slot := fun n => names[n]? <|> LocalCall.lender? prior.localCalls t.text n
    let (f,hint) := callee.inputStorage f hints slot path (args[·]?)
    -- A full physical frame can lend a place above. A bare value here
    -- needs its own slot if the callee can replace or consume it.
    let detach := mode.isEmpty && callee.detachesValue f complete prior.calls prior.shapes
    let lexical := !prior.outer.isEmpty
    let computed := mode.isEmpty && (computedInput arg || bits)
    -- A reader can borrow a fresh owner. Its caller keeps it on both exits.
    let reader := callee.mode f == .read
    let temporary := computed && callee.mode f == .take
    let home := prior.choiceLenders?.bind (·.slots.lookup (a.site,f.name))
    modify fun st => match home with
      | some ⟨slot,some ty⟩ => {st with types := st.types.insert slot ty}
      | _ => st
    let grant := home.map (·.slot)
    let before := if (f.byValue || (!complete && detach) || (reader && mode.isEmpty && grant.isNone)) && !hint.any prior.isScalar
      then some prior.types else none
    let operand := do
      unless temporary do return ← eval.callInput t callee f a arg mode hint grant typed?
      if let some v ← eval.application? arg hint none then return v
      let ty ← hint.elim (bindingType arg) pure
      eval.value arg (some (← freshSlot ty))
    let evaluated := (!complete || callee.logical) && !(arg matches .name _)
    let slot ← inputSlot operand (detach || evaluated || i < last)
    let v := slot.1
    let mut snap? := none
    -- An identity conversion may reuse a place. Lend the resulting scalar value.
    if evaluated && slot.2 && grant.isNone && (f.type.bind (calls.formalType? callee) matches some (.ref _)) then
      snap? := (← placeType v).filter (← get).isScalar
    -- The lender plan has already reserved a separate slot for this input.
    if detach && grant.isNone then
      if !complete && v.front.isDigit then snap? := some "word"
      else if slot.2 then snap? := (← placeType v).filter (!calls.lendsArray f ·)
    if captures?.isSome && f.byValue && before.any (·.contains v) then
      let s ← get
      snap? := (← placeType v).filter (!s.calls.canForget s.shapes ·)
    if snap?.isNone && mode.isEmpty then
      let mut save := InputEdits.savedRead grants v
      if !save && slot.2 && i < last then
        let edits ← changes.elim (InputEdits.collect path (editedOperands none) args) pure
        changes := some edits
        save := edits.changesAfter i v
      -- An array supplied for a slice lends its storage.
      if save && !(f.type.bind (calls.formalType? callee)).any (fun ty => ty.isView || ty matches .slice _) then
        snap? := (← placeType v).filter (!calls.reborrows ·)
    -- An ordinary input has no frame identity. Report the written
    -- argument even if no snapshot is needed and Core sees the slot.
    if !(← get).importedPlaces.isEmpty && form.requiresOrigin f snap?.isSome && (placePath arg).isSome then
      checkImportedPlace (fun _ => arg.site) t.tagName callee f.name v
    let capture : Compile String := do
      let some ty := snap? | pure v
      let (op,kind) := calls.detachInput (← get).shapes ty
      let tmp ← freshSlot kind
      emit arg.site [op,tmp,v]
      pure tmp
    let value ← if !mode.isEmpty then pure v
      else if snap?.isSome && observedTypes.any (fun types => v.contains '.' && !types.contains v) then do
        -- The copy materializes a field. Its slot is the register held through later operands.
        let dst ← capture
        Observe.read dst (pure dst)
      else if complete && observedTypes.any (fun types => v.contains '.' && !types.contains v) &&
          (f.type.bind (calls.formalType? callee) matches some (.ref _)) then pure v
      else Observe.read v capture
    if mode.isEmpty then
      let s ← get
      reads := reads.add s.calls s.shapes callee f s.types value i
    if lexical then captureUse value (callee.captureMode f)
    names := names.insert f.name value
    let retained := snap?.isSome || (computed && grant.isSome) ||
      (before.any (!·.contains value) && (← get).types.contains value)
    if temporary || retained then
      let s ← get
      unless (← placeType value).any (s.calls.canSkipInputDrop s.shapes reader detach) do
        closeOnExit a.site ["drop",value] (retained && !transfers f)
  reads := reads.separateCaptures s.calls callee s.types captures
  for ⟨pos,formal,ty,op⟩ in reads.pending do
    checkImportedPlace (fun _ => (inputOperand args[pos]!).1.site) t.tagName callee formal (names.get! formal)
    let dst ← freshSlot ty
    emit t.toSite [op,dst,names.get! formal]
    names := names.insert formal dst
  if separate && !residents.rows.isEmpty then
    residents := {residents with separate}
    let s ← get
    let checks := Id.run <| residentChecks s.calls t.toSite residents.rows residents.windows.extent? (savedCoordinate s t.toSite)
    for ⟨item,mode,cuts⟩ in checks do
      let probe := if mode.isEmpty then item else Expr.unary (t.toSite.token mode) item
      let loan ← eval.value probe
      for (path,a,n) in cuts do
        let src := ".".intercalate (loan :: path)
        let some (op,ty) := s.calls.window? ((← placeType src).getD "") false
          | problem t "expected a resident window"
        let dst ← freshSlot ty
        emit t.toSite [op,dst,src,a,n,"?"]
        emit t.toSite ["drop",dst]
      emit t.toSite ["drop",loan]
  if !children.isEmpty then
    let child := (← get).inputViews.child
    unless children.size == (callee.inputs.takeWhile (fun f => f.type.any child)).length do
      problem t "supply both leading child windows together"
    let parent := names.get! callee.inputs.head!.name
    let grant ← ChildCall.prepare t.toSite parent children separate
    residents := {residents with child? := some grant}
  -- Open caller windows here. Resident labels denote places in the
  -- editor and can coincide with unrelated names in the caller.
  let separate := separate || !residents.rows.isEmpty
  if (separate && !windows.isEmpty) || (captures?.isNone && windows.size ≥ 2 &&
        (windows.size > 2 || !windows.values.any (·.start == "0")) && args.any Sibling.namedCut) then
    let fields := if residents.rows.isEmpty then callee.inputs else
      callee.inputs.filter fun f => !residents.rows.any (fun r => (r.paths.lookup f.name).isSome)
    let slots := fields.map fun f => (f,names.get! f.name)
    let places ← lendArguments t slots (fun _ f => windows[f.name]?) (if separate then .grant else .call)
    for (f,src) in slots, dst in places do
      if dst != src then
        names := names.insert f.name dst
        if !separate then windows := windows.erase f.name
    if separate then windows := {}
  let mut owners := (inputs.advance (← get).closing).owners
  -- A physical call writes straight to the caller's result places.
  if complete && captures?.isNone && !owners.isEmpty then
    let (held,rest) := owners.partition (TemporaryOwner.lent ((← get).calls.frameLenders callee))
    unless held.isEmpty do
      retainLenders enclosing (held.reverse.toList.map (·.toClose))
      for owner in rest do protect owner
      owners := rest
  return {names,windows,residents,owners,cuts := ⟨saved,views,rows.arrays⟩}

/-- Give the occupancy checker the authored call and role when there is
    no destination name to report for a fresh or returned owner. -/
private def unboundResult (t : Token) (name ty : String)
    (scratch := false) : Compile String := do
  let slot ← resultSlot t.toSite ty scratch
  let s ← get
  unless (Core.TypeExpr.builtinAtom ty).any (·.isScalar) || (s.shapes.lookup? ty).any (·.forget) do
    let label := if name == SourceSlots.anonymousResult then "" else s!" '{name}'"
    let result := s!"result{label} of '{t.tagName}'"
    set {s with slotLabels := (slot,result) :: s.slotLabels}
  return slot

private def publishSuccess (t : Token) (callee : Callable) (success : List Source.Formal)
    (names : Std.HashMap String String) (destinations : Array String)
    (expected : Option String) (release : Compile Unit) : Compile (Array String) := do
  -- A taken input returned on success still occupies the caller's original
  -- place. Stage it before tuple assignments can overwrite another result.
  let published ← success.toArray.mapM fun f => do
    let src := names.get! f.name
    unless f.live do return src
    let ty := (← placeType src).getD (f.type.getD "word")
    let dst ← if destinations.isEmpty then do
      let paths := callee.frame.logical.bind (·.inputPaths?)
      let name := (paths.bind (·.lookup f.name)).elim f.name (".".intercalate ·)
      unboundResult t name ty
    else resultSlot t.toSite ty
    emit t.toSite ["move",src,dst]
    return dst
  if let #[result] := published then
    let dst := destinations[0]?
    let s ← get
    if let some (ty,conversion) ← callee.resultConversion? s.shapes s.calls.storageType? placeType result dst expected then
      -- The reply is already in its slot. Conversion belongs to the caller.
      release
      let out ← dst.elim (freshSlot ty) pure
      match conversion with
      | .integer r => readInteger t.toSite out result r
      | .requiresCast actual => conversionError t out ty s!"'{t.tagName}' returns {(s.calls.nominalsAt t.toSite).visible actual}"
      return #[out]
  unless destinations.isEmpty do
    for (src,dst) in published.zip destinations do publishResult t.toSite dst src
  release
  return if destinations.isEmpty then published else destinations

/-- Physical slots after evaluating the inputs and substituting loan origins.
    Computed owners still unwind on any refusal before entry. -/
structure PreparedCall extends SuppliedInputs where
  callee : Callable
  inputs : Array Expr
  success : List Source.Formal
  fresh : Array (Source.Formal × String)
  bound : Std.HashMap String String
  destinations : Array String

def PreparedCall.captures (c : PreparedCall) := c.cuts

private def inputHints (t : Token) (c : Callable) (args : Array Expr)
    (results : Unit → Compile (List (Option String))) (complete := false) : Compile (Std.HashMap String String) := do
  if c.typeParams.isEmpty then return {}
  let targets ← results ()
  letI := operandLift t
  (operandHints (← get) (bindingHint true)).nestedHints c args.toList targets complete

def Evaluator.prepareCall (eval : Evaluator) (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none)
    (test? : Option TestedCall := none)
    (captures? : Option WorkerCaptures := none) (separate := captures?.isNone) : Compile PreparedCall := do
  let ⟨t,_,callee⟩ := call
  let args ← call.operands
  let hints ← inputHints t callee args fun _ => match dests with
    | some ds => ds.toList.mapM Destination.expectedType
    | none => pure [expected]
  -- A result may borrow a later input, so evaluate all supplied actuals
  -- before allocating vacant result storage and substituting loan origins.
  let declared := (← get).newlyDeclared
  let ⟨places,windows,residents,owners,cuts⟩ ← inline <| Observe.group <|
    eval.captureInputs .expression t callee args hints separate captures?
  let mut names := places
  let callee ← inferResultStorage residents t callee names dests expected
  let formals := callee.frame.formals
  let typeOf := callee.frame.withTypes id
  let success := callee.results true (some typeOf)
  if test?.isSome then
    for owner in owners do
      if !owner.onSuccess && success.any (·.name == owner.formal) then
        problem (owner.site.token owner.formal) s!"bind '{owner.formal}' before this test and pass it with 'move' to recover it on success"
  let mut destinations := #[]
  let mut bound : Std.HashMap String String := {}
  let calls := (← get).calls
  let captures := (← get).localCalls
  let storage := fun (f : Source.Formal) =>
    inline (calls.resultPlace ((typeOf f).getD "word") fun n =>
      (names[n]? <|> LocalCall.lender? captures t.text n).getD n)
  if let some ds := dests then
    unless ds.size == success.length do
      problem t s!"{t.tagName} returns {success.length} results but the caller binds {ds.size}"
    for (f,d) in success.toArray.zip ds do
      let n ← d.locate (storage f).ty
      bound := bound.insert f.name n
      destinations := destinations.push n
  let singleVisit := (← get).singleVisit
  let reuse := Callables.freshResults declared (← get).newlyDeclared (destinations.size > 1)
  let mut fresh := #[]
  for f in formals do
    unless f.live do
      let tmp ← if dests.isNone then unboundResult t f.name (storage f).ty true else do
        let place := storage f
        let st ← get
        let dst := bound[f.name]?.filter fun n =>
          let target := st.shapes.placeType? st.types n
          place.directTo callee st.shapes target || (singleVisit && reuse.get n && target.any (calls.inlineResult place.ty))
        dst.elim (resultSlot t.toSite place.ty) pure
      names := names.insert f.name tmp
      fresh := fresh.push (f,tmp)
  return {names,windows,residents,owners,cuts,callee,inputs := args,success,fresh,bound,destinations}

/-- Edit a wrapped position while the call holds its field loan. The
    usual closing scope repacks the current child on either return. -/
private def PreparedCall.openPositions (p : PreparedCall) (site : Site) : Compile PreparedCall := do
  let formals := p.callee.frame.formals
  let projected (f : Source.Formal) :=
    f.mode == .edit && f.type.any (·.contains '@') && (p.names.get! f.name).contains '.'
  unless formals.any projected do return p
  let st ← get
  let mut names := p.names
  for f in formals do
    let arg := p.names.get! f.name
    let some (root,ty) := st.shapes.positionEdit? st.types (fun n => p.names[n]?) f arg | continue
    let child ← freshSlot ty
    emit site ["unpack",root,child]
    closeOnExit site ["pack",root,child]
    names := names.insert f.name child
  return {p with names}

private def PreparedCall.enter (p : PreparedCall) (t : Token) (edge : Core.Check.Continuation) : Compile Unit := do
  let args := frameArguments p.callee.frame.formals (·.name) p.names p.windows
  if p.residents.isEmpty then emitCall t.toSite (p.callee.applied t.text) args edge
  else emit t.toSite ((← p.residents.operation t p.callee args) ++ edge.words)

def PreparedCall.branch (p : PreparedCall) (t : Token) (yes no : String) : Compile Unit := do
  let enclosed := (← get).closing
  let active ← p.openPositions t.toSite
  branchInputs t.toSite enclosed (fun a b => active.enter t (.branch a b)) yes no

def PreparedCall.workerFrame (p : PreparedCall) (t : Token) : Compile (WorkerFrame × Extents) := do
  unless p.residents.isEmpty do
    problem t "pass an incoming view to a parallel worker"
  let args := p.callee.frame.formals.map (fun f => p.names.get! f.name)
  let site := fun name =>
    let pos := p.callee.inputs.findIdx (·.name == name)
    (inputOperand p.inputs[pos]!).1.site
  return (← Frame.workerFrame t.toSite t.text p.callee args site, p.windows)

def PreparedCall.worker (p : PreparedCall) (t : Token) : Compile WorkerOperands := do
  let (slots,windows) ← p.workerFrame t
  return .declared slots windows

def workerReader (site : Site) (src ty : String) (open? : Option String) : Compile String := do
  let dst ← freshSlot ty
  if let some op := open? then
    let n ← freshWord
    emit site (Core.FieldProjection.words n src ["len"])
    emit site [op,dst,src,"0",n,"?"]
  else emit site ["borrow.place",dst,src]
  return dst

/-- Acquire disjoint windows only after both workers finish evaluating inputs. -/
def parallelWorkers (t : Token) (left right : WorkerOperands) : Compile (List String) := do
  let s ← get
  left.joined right s.calls s.signature placeType (workerReader t.toSite) (lendArguments t · · .grant)

/-- A returned take is already in the original input slot. -/
def PreparedCall.fields (p : PreparedCall) (ok : Bool) : List (String × String) :=
  (if ok then p.success else p.callee.failureResults).map fun f => (f.name, p.names.get! f.name)

def PreparedCall.release (p : PreparedCall) (unstarted := false) : Compile Unit := do
  for owner in p.owners.reverse do
    if unstarted || owner.onSuccess then emitClose owner.site owner.toClose

/-- A physical frame can return a temporary in its input slot on just
    one exit. Only release the copy when that slot survives. -/
private def PreparedCall.returnedInputs (p : PreparedCall) (ok : Bool) : Std.HashSet String :=
  if p.callee.logical || p.owners.all (·.onSuccess) then {} else
  let exit_ := if ok then p.callee.frame.ok else p.callee.frame.err
  exit_.withLive fun alive => .ofList ((p.callee.inputs.filter alive).map (·.name))

/-- Carry lenders of the selected exit into the caller or match arm. -/
def PreparedCall.retain (p : PreparedCall) (ok : Bool) : Compile PreparedCall := do
  if p.owners.isEmpty then return p
  let lenders := (← get).calls.resultLenders p.callee (results := p.callee.results ok)
  let returned := p.returnedInputs ok
  let owners := if returned.isEmpty then p.owners else
    p.owners.map fun o => {o with onSuccess := o.returned returned}
  let (held,done) := owners.partition (TemporaryOwner.lent lenders)
  for o in held do protect o
  return {p with owners := done}

private def entered (enclosing : List Close) (owners : Array TemporaryOwner)
    (failure : Std.HashSet String) : Compile Unit := do
  let returned := TemporaryOwner.returned failure
  unless owners.all returned do
    modify fun s => {s with closing := enclosing}
    for owner in owners do
      if returned owner then protect owner

private def PreparedCall.perform (prepared : PreparedCall) (t : Token)
    (expected : Option String := none) (test? : Option TestedCall := none) : Compile (Array String) := do
  let ⟨⟨names,_,_,owners,_⟩,callee,_,success,fresh,bound,destinations⟩ := prepared
  let enclosing := (← get).closing.drop owners.size
  let failure := Std.HashSet.ofList ((callee.failureResults).map (·.name))
  let returned := if callee.logical then failure else prepared.returnedInputs false
  entered enclosing owners returned
  if let some test := test? then
    -- Refusal may consume a private input that success keeps.
    if !callee.logical && owners.any (!·.onSuccess) then
      let no ← recoveryTarget ⟨test.refused,(enclosing.head?.map (·.id)).getD 0⟩
      let yes ← freshLabel
      prepared.branch t yes no
      mark t.toSite yes
      modify fun s => {s with closing := enclosing}
      (← prepared.retain true).release
      jump t.toSite test.accepted
    else branchInputs t.toSite enclosing (prepared.branch t) test.accepted test.refused
    return #[]
  let keep := (← get).mark
  let active ← prepared.openPositions t.toSite
  let refused := fresh.filter fun (f,_) => failure.contains f.name
  if refused.isEmpty then active.enter t .propagate
  else
    let ok ← freshLabel
    let err ← freshLabel
    active.enter t (.branch ok err)
    mark t.toSite err
    for (f,tmp) in refused do
      if let some dst := refusalBinding? bound[f.name]? then publishResult t.toSite dst tmp
      else emit t.toSite ["drop",tmp]
    emitFailure t.toSite
    mark t.toSite ok
  let opened := (← get).mark != keep
  if opened then closeTo keep
  if opened || !owners.isEmpty then modify fun s => {s with closing := enclosing}
  publishSuccess t callee success names destinations expected do
    (← prepared.retain true).release

def Evaluator.lowerCall (eval : Evaluator) (call : ResolvedCall) (dests : Option (Array Destination))
    (expected : Option String := none)
    (test? : Option TestedCall := none) : Compile (Array String) := do
  let separate := test?.isSome || !call.callee.retainsOnRefusal
  let prepared ← eval.prepareCall call dests expected test? (separate := separate)
  prepared.perform call.target expected test?

def Evaluator.lendResults? (eval : Evaluator) (dst : Option (List String))
    (values : List Expr) (exit_ := false) : Compile (Option (Array String)) := do
  let env ← get
  let grant (site : Site) (types : List String) (args : List Expr) (places : Option (List String)) := do
    let callee := Sibling.callable ⟨site.line,.text [],env.file,site.column⟩ types
    let name := site.token ""
    let dest := places.map (·.toArray.map Destination.place)
    let p ← eval.prepareCall ⟨name,args.toArray,callee⟩ dest (separate := false)
    -- A staged grant already owns its children. Reborrow each one
    -- into the requested output layout without a forwarding worker.
    let sources := callee.inputs.map (fun x => p.names.get! x.name)
    if p.windows.isEmpty && p.residents.isEmpty && p.owners.isEmpty && Vive.allDistinct sources then
      for src in sources, (_,dst) in p.fresh do emit site ["borrow.place",dst,src]
      let slots ← publishSuccess name callee p.success p.names p.destinations none (pure ())
      return slots.toList
    let target ← siblingWorker name types
    return (← p.perform (site.token target)).toList
  -- A return lends every result together. A local tuple requests a
  -- joint grant by repeating its parent. Earlier loans can otherwise expire.
  let place := if exit_ then env.path else id
  let slots ← Sibling.results? env.calls place placeType bindingType grant dst values
  return slots.map List.toArray

/-- Opaque physical roles stay in order until Core expands them. -/
private inductive BoundFrame where
  | places (args : List String)
  | prepared (callee : Callable) (inputs : SuppliedInputs)

/-- Core can supply implicit grants and expand physical member lists.
    Without one operand per declared role, only places and cuts remain. -/
private def Evaluator.opaqueFrame (eval : Evaluator) (target : Token) (args : List FrameActual) : Compile BoundFrame := do
  let last := lastEdit args (·.value.edits)
  let mut saved : WindowCaptures := {}
  let mut actuals := #[]
  for actual in args do
    let arg := actual.value
    match arg with
    | .place n => actuals := actuals.push n
    | .window root first count =>
      let width := windowCount (.name (target.toSite.token root)) root count
      let stride := (← cellFormat? (← nameType root)).elim 1 (·.layout.bytes)
      let (lo,n,next) ← windowBounds eval.coordinateInput first width (actuals.size < last) saved stride
      saved := next
      actuals := actuals.push s!"{root}[{lo},{n}]"
    | .resident _ => problem target "computed arguments require an expanded signature"
  return .places actuals.toList

@[inline] private def readFrame (target : Token) (known : Option CallLayout) (permitted := false) :
    Compile (List FrameActual × Option CallLayout × Option (List String)) := do
  let views := (← get).inputViews
  let written ← syntaxP (readCallOperands (← get).operand views.projectedOperand)
  let some declared := known | do
    if written.any (fun a => a.mode?.isSome || a.label?.isSome || (a.value matches .resident ..)) then
      problem target "call modes, named and computed operands require a visible signature"
    return (written,none,none)
  let (supplied,layout) ← suppliedFrame target written declared views
  let st ← get
  unless st.calls.bodySites.isEmpty do
    let (fields,places) := layout.individuals 0 supplied
    for arg in places, field in fields do
      if !field.live then
        if let .place n := arg.value then
          if let some t := arg.origin? then syntaxP (st.checkDestination {t with text := n})
  let names? := if permitted then some (frameNames supplied) else none
  let args := frameResidents target supplied layout.callee views (← get).cursor
  if st.calls.frames.isEmpty then return (args,some layout,names?)
  let place (a : FrameActual) := match a.value with
    | .place n => if a.mode?.isNone then some n else none
    | _ => none
  -- Resolve captured storage before selecting resident columns.
  -- Individual arguments can still use the same labels for local places.
  let replace := fun (a : FrameActual) n => {a with value := .place n}
  let original := declared.callee
  if !st.outer.isEmpty && args.any (fun a => (place a).any (Source.hasMarker · '%')) then
    for (n,m) in ← liftM (Closure.groupCaptures original st.calls st.file st.outer (frameNames args)) do
      captureUse n m
  let (args,layout) ← match Closure.boundCut st.calls st.file st.outer st.bindings args place replace (some original) with
    | .error why => problem target why
    | .ok none => pure (args,layout)
    | .ok (some (row,bindings)) => do
      modify fun s => {s with bindings}
      let names := frameNames row
      let cut := (original.writtenFrame names).layout.atCut st.calls 0 names
      let s ← get
      pure (frameResidents target row cut.callee s.inputViews s.cursor,cut)
  -- A place-only frame (including a staged writeback) can bypass
  -- expression evaluation. A projected group keeps its own brand.
  if !st.importedPlaces.isEmpty then
    let current ← get
    for a in args, field in layout.callee.frame.entry do
      let .slot f := field | continue
      let .place n := a.value | continue
      if f.live && f.brand.isNone then
        checkImportedPlace (fun _ => (a.operand target.toSite).site) target.tagName layout.callee f.name (current.path n)
  return (args,some layout,names?)

private def Evaluator.boundFrame (eval : Evaluator) (target : Token) (known : Option CallLayout)
    (args : List FrameActual) (cuts? : Option WorkerCaptures := none)
    (declared : Option CallLayout := none) : Compile BoundFrame := do
  let st ← get
  let overlap := known.any fun l => InputEdits.frameConflict l.callee args (·.value) st.path
    ((st.localCalls[target.text]?.map (·.actuals)).getD [])
  if !overlap && cuts?.isNone then
    let place (a : FrameActual) : Option String := do
      let .place n := a.value | none
      guard a.mode?.isNone
      return n
    if let some row := args.mapM place then return .places row
  let some layout := known.filter (fun l => l.callee.frame.entry.length == args.length) | do
    if args.any (·.mode?.isSome) then problem target "supply every frame position for this call"
    return ← Observe.group (eval.opaqueFrame target args)
  let c := layout.callee
  let fields := c.frame.entry
  let full := c.withDeclaredGrants (declared.getD layout).callee st.calls
  let separate := cuts?.isNone && ((← peek).text != "?" || !full.retainsOnRefusal)
  let child := st.inputViews.child
  let mut capture := overlap
  for a in args, field in fields do
    if let .slot f := field then
      capture := capture || match a.value with
        | .place _ => cuts?.isSome && f.byValue
        | .window .. => cuts?.isSome || separate || a.value.edits || f.type.any child ||
            Sibling.maySplit args (·.value) st.path a.value
        | .resident .. => true
    if let some mark := a.mode? then
      let .slot f := field | problem mark "write a mode on an individual place"
      unless mark.text == (c.mode f).argument do
        problem mark s!"{target.tagName}.{f.name} does not accept '{mark.text}'"
  unless capture do return ← Observe.group (eval.opaqueFrame target args)
  let mut inputs := #[]
  let mut outputs := #[]
  for actual in args, field in fields do
    let arg := actual.value
    if let .slot f := field then
      if f.live then
        inputs := inputs.push (c.frameInput st.inputViews target.toSite f actual)
        continue
    let .place n := arg | problem target s!"{frameKey field} requires a place"
    outputs := outputs.push (frameKey field,n)
  let hints ← inputHints target c inputs (fun _ => c.vacantHints outputs.toList nameType) true
  let p ← Observe.group <| eval.captureInputs .frame target c inputs hints separate cuts?
  let names := outputs.foldl (fun m (k,v) => m.insert k v) p.names
  return .prepared c {p with names}

/-- A bracketed frame operand contains two saved words. Only its
    parent still needs to be interpreted in the calling scope. -/
private def resolveFramePlace (arg : String) : Compile String := do
  if arg.back != ']' then return ← resolveArgument arg
  let root := Text.before arg '['
  return (← resolveArgument root) ++ arg.extract root.endPos arg.endPos

/-- Live operands have already been evaluated. Preserve their slots
    while a vacant result can still introduce a lexical name. -/
private def SuppliedInputs.frameRow (p : SuppliedInputs) (c : Callable) (windows : Extents) : Compile (List String) := do
  let row := frameArguments c.frame.entry frameKey p.names windows
  let some (fixed,bindings) := c.fixedInputs? (← get).bindings row | return row
  modify fun s => {s with bindings}
  return fixed

private def Evaluator.invocation (eval : Evaluator) (target : Token) (policy : CallPrefix)
    (known : Option CallLayout) : Compile Operation := do
  let site := target.toSite
  let (args,actual,names?) ← readFrame target known (policy matches .permit _)
  let writes := writebacks args
  let op (args : List String) : Compile (List String) := do
    let (symbol,raw) ← callPlaces target actual args
    let places ← raw.mapM resolveFramePlace
    let places ← writebackWords (fun t => outputPlace t "word") places writes
    let st ← get
    match policy.opcode st.calls st.file (names?.getD raw) with
    | .ok kind => return kind :: symbol :: Source.Call.given places
    | .error why => problem target why
  let inputs := if writes.isEmpty then actual else actual.map (fun l => (l.callee.stagedInputs writes).layout)
  match ← eval.boundFrame target inputs args (declared := known) with
  | .places args => return .single site (← op args)
  | .prepared c p =>
    let actuals ← p.frameRow c p.windows
    let words ← if p.residents.isEmpty then op actuals else do
      if policy matches .isolated | .permit _ then problem target "an indexed edit requires an ordinary call"
      unless writes.isEmpty do problem target "an indexed edit cannot stage a scalar result"
      let dests := c.successResults.map fun f => Destination.place (p.names.get! f.name)
      let full := c.withDeclaredGrants (known.elim c (·.callee)) (← get).calls
      let layout ← inferResultStorage p.residents target full p.names (some dests.toArray) none
      let (formals,individuals) := (layout.writtenFrame actuals).layout.individuals 0 actuals
      declareCallOutputs target layout formals individuals
      -- A projected input names its formal until the selected row
      -- supplies the place. It has no slot in the caller.
      let places ← (c.frame.entry.zip actuals).mapM fun (f, x) =>
        if p.residents.rows.any (fun row => (row.paths.lookup (frameKey f)).isSome) then pure x else resolveArgument x
      let cut := Source.Call.parse (Source.Call.given places)
      pure ((← p.residents.operation target layout cut.operands.get!) ++ cut.grants)
    if p.owners.isEmpty then return .single site words
    let enclosing := (← get).closing.drop p.owners.size
    entered enclosing p.owners (Std.HashSet.ofList (c.failureResults.map (·.name)))
    return .single site words (some enclosing)

private def callLayout (site : Site) (name : Token) (target : String) : Compile (Token × Option CallLayout) := do
  let linked := targetToken name target
  let t := {linked with line := site.line, column := site.column, part := site.part}
  let c ← lookupCall t
  return (t,c.map Callable.layout)

private structure WorkerJob where
  target : Token
  layout? : Option CallLayout
  args : List FrameActual

private def readWorker : Compile WorkerJob := do
  let ⟨start,_,name⟩ ← syntaxP (CallHead.read true)
  let (t,declared) ← callLayout start.toSite name (← callAt name)
  let (args,c,_) ← readFrame t declared
  if args.any (·.writeback?.isSome) then problem t "a staged word result requires a direct call"
  return ⟨t,c,args⟩

/-- A full frame inherits the declared mode even if no marker was written. -/
private def WorkerJob.fields (job : WorkerJob) (s : State) : Array (WorkerField String) := Id.run do
  let some layout := job.layout? | return #[]
  let mut windows := #[]
  for a in job.args, field in layout.callee.frame.entry do
    let .slot f := field | continue
    if f.live && (a.value matches .resident ..) then
      windows := windows.push (layout.callee.frameInput s.inputViews job.target.toSite f a)
  return WorkerField.edits s.path windows

private def Evaluator.frameWorker (eval : Evaluator) (job : WorkerJob) (cuts : WorkerCaptures) :
    Compile (WorkerOperands × WorkerRelease × WorkerCaptures) := do
  let ⟨t,c,args⟩ := job
  let worker (values : List String) (windows : Extents) : Compile WorkerOperands := do
    let (symbol,places) ← callPlaces t c values
    let row ← places.mapM resolveFramePlace
    let some layout := c | return .raw (workerCut symbol row)
    unless layout.callee.frame.entry.length == row.length do return .raw (workerCut symbol row)
    let (_,slots) := layout.individuals 0 row
    let site := fun name =>
      let pos := layout.callee.frame.entry.findIdx fun
        | .slot f => f.name == name
        | _ => false
      (inputOperand (args[pos]!.operand t.toSite)).1.site
    let frame ← Frame.workerFrame t.toSite symbol layout.callee slots site
    return .declared frame windows (layout.markers row)
  match ← eval.boundFrame t c args (some cuts) with
  | .places args => return (← worker args {},{},cuts)
  | .prepared f p =>
    unless p.residents.isEmpty do problem t "an indexed edit requires an ordinary call"
    let row ← p.frameRow f {}
    return (← worker row p.windows,WorkerRelease.prepare f p.owners.reverse.toList,p.cuts)

/-- Check written places before substitution. Selectors keep their spelling,
    and the expression reader checks each typed input in its own scope. -/
private def primitiveInputs (s : State) (op : String) :
    Parse (Callables.PrimitiveArgs ⊕ StorageInputs) := do
  let row ← readPrimitive s.inputViews op (s.operandText [",",")"])
  if !s.calls.bodySites.isEmpty then
    let (tokens,values) := match row with
      | .inl args => (args.tokens,[])
      | .inr p => (p.tokens.toList,p.values)
    for t in tokens, i in [:tokens.length] do
      if let some why := s.missingInput? t then
        if !values.any (·.2.1 == i) && Source.operandRole (op :: tokens.map Token.text) (i+1) == .place then
          Surface.parseError t "S_NAME" why
  return row

private def Evaluator.primitive (eval : Evaluator) (start name : Token) : Compile Operation := do
  let op := name.text
  if op == "call" || op.startsWith "call." then problem start "use 'invoke' for a physical call"
  if op matches "clear" | "drop" then syntaxP (requireLexical name)
  let s ← get
  let emitOp := fun (args : Callables.PrimitiveArgs) => primitiveOperation start op args.words args.tokens
  try
    match ← syntaxP (primitiveInputs s op) with
    | .inl args => return .single start.toSite (← emitOp args)
    | .inr p =>
      let c := p.signature
      let offered := p.values.map fun (f,_,e) => c.frameInput s.inputViews start.toSite f (.input e)
      let given ← Observe.group <| eval.captureInputs .primitive name c offered.toArray {} true
      -- Only the computed inputs are physical. Destinations and selectors
      -- in the rest of the primitive row still use their written scope.
      let names ← given.frameRow c {}
      let tokens ← p.supply op names (fun x => captureWord start.toSite x)
      let words ← emitOp (← liftM (s.calls.fieldArgs op tokens))
      if given.owners.isEmpty then return .single start.toSite words
      return .single start.toSite words (some ((← get).closing.drop given.owners.size))
  catch error =>
    -- A hidden procedure can have the spelling of a primitive.
    requireVisibleCall (start.toSite.token op)
    throw error

def Evaluator.operationHead (eval : Evaluator) : Compile Operation := do
  if let some site ← syntaxP parallelHead then
    let enclosing := (← get).closing
    let lhs ← readWorker
    expect "|"
    let rhs ← readWorker
    let st ← get
    let (a,left,cuts) ← eval.frameWorker lhs {fields := lhs.fields st ++ rhs.fields st}
    let (b,right,_) ← eval.frameWorker rhs cuts
    let jobs ← parallelWorkers (site.token "parallel") a b
    modify fun s => {s with closing := enclosing}
    return .joined site jobs left right
  let ⟨start,policy,name⟩ ← syntaxP CallHead.read
  if policy matches .primitive then return ← eval.primitive start name
  let (t,c) ← callLayout start.toSite name (← callAt name)
  eval.invocation t policy c

end Expressions

end Vive.Surface.Frame
