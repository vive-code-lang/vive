-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Sequences
import Vive.Compiler.Correspondence.Framed.Branches
import Vive.Compiler.Correspondence.Framed.Returns
import Vive.Compiler.Correspondence.Framed.Owners

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

def install (handler : String) : Read Unit :=
  modify fun s => {s with scope := s.scope.install handler}

def handler (site : Site) (body : Read Unit) : Read Unit := do
  let rescue ← label
  let outer := (← get).blockValue?
  let past := (← get).pastLabel
  let before ← modifyGet fun s =>
    (s.program.toCommandRows, {s with program.toCommandRows := {}, pastLabel := true})
  mark site rescue
  body
  if ← fallsThrough then decline site
  modify fun s =>
    {s with
      handlers := s.handlers.push s.program.toCommandRows, program.toCommandRows := before, pastLabel := past,
      blockValue? := s.blockValue?.map (Surface.Frame.BlockValue.savedHandler outer s.handlers.size)}
  install rescue

private def initialValue (token : Surface.Token) (ty : String) (e : Expr) : Read String := do
  let key := token.text
  let dst ← localStorage key (← initialType ty e)
  discard <| valueInto e dst
  nameLocal key dst
  return dst

def shareInitial (key : Surface.Token) (slot ty : String) (rest : List Surface.Token) : Read Unit := do
  for n in rest do discard <| initialValue n ty (.name (key.toSite.token slot))

def initialHint (e : Expr) (projecting := false) : Read String := do
  if (← (operandContext (← read) (← get)).unresolved? [e]).isSome then
    throw "anonymous constructor needs an expected type"
  (term e).toInput.typeHint projecting

private def bindInitial (key : Surface.Token) (ty : Option String) (input : Expr) (rest : List Surface.Token := []) :
    Read String := do
  let e ← resultOperand input
  if ty.isNone then
    if let some slots ← applied? e (some [.binding key.text true]) then return slots.head!
  let ty ← ty.elim (initialHint e) pure
  let slot ← initialValue key ty e
  shareInitial key slot ty rest
  return slot

/-- An authored origin refers to the place in scope before the binding. -/
def localType (raw : String) : Read String := do
  let ty := (← read).calls.nominals.annotation raw
  if ty.contains '@' then return Surface.Frame.mapAnchors ty (← get).scope.names.place
  return ty

private def localPlace (x : Surface.Frame.LocalGroup) : Read Unit := do
  let ctx ← read
  let ty ← x.ty?.mapM localType
  match x.initial? with
  | none =>
    for n in x.first :: x.rest do
      let expected := ty <|> (← (ctx.source.defaults.lookup n.text).mapM localType)
      discard <| introduce n.text (expected.getD "word")
  | some input => discard <| bindInitial x.first ty input x.rest

private def declareAlias (seen : Surface.Frame.PlaceIndices) (b : Surface.Frame.PlaceBinding) : Read Surface.Frame.PlaceIndices := do
  let s ← get
  let cursor := Phrase.cursor (← syntaxContext) []
  let (indices,seen) ← b.capture seen s.scope.names.place fun position => do
    if let .literal _ n := position then return Surface.PlaceIndex.literal n
    let value ← coordinateInput (Surface.Frame.placeCoordinate cursor position)
    return Surface.PlaceIndex.saved (← saveIndex position.site value)
  bindPlaceNames b indices
  return seen

def namePlace (b : Surface.Frame.PlaceBinding) : Read Unit := do discard <| declareAlias {} b

private structure OctetTarget where
  row : Selected
  first : String
  count : String
  coordinates : List String

/-- Save all selecting coordinates before evaluating the field subscript.
    The read side of a compound assignment uses the identical row. -/
private def holdArray (p : Selected) : Read (Expr × OctetTarget) := do
  let some (.array count .octet) := (← read).calls.storageType? p.ty | throw "expected an indexed octet array"
  request p.root .edit
  let coords ← p.path.coordinates.mapM fun e => do
    let x ← hold e (← inputSlot (coordinateInput e))
    return (x.saved,← savedIndex e x.saved)
  let some old := p.path.atIndices (coords.reverse.map Prod.snd) | throw "missing indexed receiver"
  return (old.val.rebuild,⟨p,"0",toString count,coords.map Prod.fst⟩)

private def writeArray (site : Site) (origin : WrittenStore) (base : Expr) (dest : OctetTarget)
    (offset value : String) (select : (String → Read Unit) → Read Unit) : Read Unit := do
  if dest.row.view then
    let .field src _ := base | throw "expected a selected byte layout"
    let loc := src.site
    let view := Expr.window src loc (.literalAt loc 0) (.name (loc.token ".."))
    let out ← temporary "mutbytes"
    discard <| Framed.value (.unary (loc.token "edit") view) (some out)
    select fun fmt => effect site "bytes.write" [out,offset,fmt,value] .propagate
    effect loc "drop" [out]
  else
    select fun fmt => publishOctets site origin dest.row dest.coordinates dest.first dest.count offset fmt value

def write (site : Site) (origin : WrittenStore) (block? : Option (String → Read Unit) := none) : Read Unit := do
  let target := origin.target
  let e := origin.value
  let path := if (Surface.Frame.Expressions.indexedWindow? target).isSome then (term target).resultPath? else none
  let opened ← path.elim (pure none) (·.acquire true)
  if ← replaceCell? site origin block? opened then return
  let target := (opened.bind fun slot => path.map fun p => (p.select slot).term).getD target
  let target := (← fixedLocation? target).getD target
  match target with
  | .index receiver at_ index =>
    let order := Surface.Frame.orderedField? receiver
    let (base,width) ← match order with
      | none => byteAccess receiver index.bytePosition?.isSome
      | some p => do
        let operand := term p.source
        let src := ((← operand.path?.bindM (·.prepare? true)).getD operand).term
        let src := ((← byteProjection? src).map Prod.fst).getD src
        pure (.field src p.tag, if index.bytePosition?.isSome then 1 else p.layout.bytes)
    let offset := index.bytePosition?.getD index
    let (base,close,packed) ← match base with
      | .field range@(.window src loc first count) key => do
        let open_ := fun range => do
          let slot ← value (.unary (loc.token "edit") range) (some (← temporary "mutbytes"))
          pure (Expr.field (.name (loc.token slot)) key, some loc, none)
        let some row ← selected? src | open_ range
        let (input,dest) ← holdArray row
        let range := Expr.window input loc first count
        if row.view then open_ range else do
          -- A resident editor publishes the write. Test the window before
          -- evaluating the relative offset, retaining both original cuts.
          let some w := (term range).toInput.window? | throw "missing resident range"
          let (cut,held) ← residentBounds w row.path row.root dest.coordinates.toArray true {}
          let some (a,n) := cut.extent? | throw "missing resident limits"
          consumes held.reads.toList
          let input := Expr.window input loc (← savedPosition loc a.saved) (← savedPosition loc n.saved)
          let loan ← value input (some (← temporary "bytes"))
          effect loc "drop" [loan]
          pure (.field input key,none,some {dest with first := a.saved,count := n.saved})
      | .field src tag => do
        let some row ← selected? src | pure (base,none,none)
        let (saved,dest) ← holdArray row
        pure (.field saved tag,none,some dest)
      | _ => pure (base,none,none)
    let owner ← ownerField base
    let format := if owner then none else order.map (·.layout) <|> Surface.Frame.PackedLayout.access? base
    let endian ← order.mapM fun p => do hold p.order (← inputSlot (wordInput p.order) (mayWrite offset || block?.isSome || mayWrite e))
    let index_ ← inputSlot (coordinateInput offset)
    let held ← if block?.isSome then hold offset index_ else holdBefore offset index_ e
    let i ← byteOffset at_ held.saved width
    let rhs ← if let some op := origin.update then do
      let position ← savedPosition offset.site i
      let prior := match base,endian with
        | .field src tag, some ord =>
          let code := ord.saved.toNat?.elim (.name (tag.toSite.token ord.saved)) (Expr.literalAt tag.toSite)
          Expr.call tag.methodSuffix #[src,code]
        | _,_ => base
      let old := Expr.index prior at_ (if format.isSome then position.atByte else position)
      pure (Expr.binary op old e)
    else if let some supply := block? then do
      let result ← temporary ((format.bind (·.precision)).elim "word" (·.spelling))
      supply result
      pure (Expr.name (e.site.token result))
    else pure e
    let v ← (format.bind (·.precision)).elim (wordInput rhs) (floatPayload rhs)
    consumes (endian.toList ++ [held])
    let select := fun (write_ : String → Read Unit) => do
      let some fmt := format | throw "unknown byte layout"
      if let some ord := endian then packedOrder site fmt ord.saved write_
      else write_ fmt.raw
    if let some dest := packed then return ← writeArray site origin base dest i v select
    let (root,fields) ← address base
    if fields.isEmpty || owner then
      let place := if owner then ".".intercalate (root :: fields) else root
      effect site ((← carrier place) ++ ".store") [place, i, v] .propagate
    else
      withPackedPlace base true fun view op =>
        select fun layout => effect site op [view, i, layout, v] .propagate
    if let some end_ := close then effect end_ "drop" [root]
  | .field .. =>
    let (root, fields) ← address target
    request root .edit
    let dst := ".".intercalate (root :: fields)
    if let some supply := block? then return ← supply dst
    let rhs := origin.update.map (Expr.binary · target e) |>.getD e
    discard <| valueInto rhs dst
  | _ => throw "unsupported assignment target"

def tuplePlace (n : Surface.Token) : Read (Option String) :=
  if n.text == "_" then pure none else some <$> writablePlace n.text

def yieldSlot (dst : String) (e : Expr) : Read String := do
  let s ← get
  (operandContext (← read) s).yieldPlace s.blockValue? dst ((← typeOf dst).getD "word")
    e (temporary ·) fun b => modify fun st => {st with blockValue? := some b}

def tuple (names : List Surface.Token) (fresh : Bool) (es : List Expr) (slots : List (Option String) := [])
    (yielding := false) : Read (List String) := do
  if let [e] := es then
    let targets : List Destination := if slots.isEmpty then
        names.map fun n => if n.text == "_" then .temporary else .binding n.text fresh
      else slots.map (·.elim .temporary .place)
    if let some outputs ← applied? e (some targets) then
      if yielding then for slot in outputs do afterYield e.site slot
      return outputs
  unless names.length = es.length do throw "tuple assignment arity"
  if fresh then
    let one := fun e => do
      let e ← resultOperand e
      if let some outputs ← applied? e none then
        let [out] := outputs | throw "expected one result in each tuple position"
        return out
      valueInto e (← temporary (← initialHint e))
    let siblings ← siblingResults? none es
    let slots ← siblings.elim (es.mapM fun e => do
      let slot ← one e
      if yielding then afterYield e.site slot
      return slot) pure
    if yielding && siblings.isSome then for e in es, slot in slots do afterYield e.site slot
    for (n, src) in names.zip slots do nameLocal n.text src
    return slots
  let places ← if slots.isEmpty then names.mapM tuplePlace else pure slots
  let places ← (places.zip es).mapM fun (place,e) => do
    if let some dst := place then return ← if yielding then yieldSlot dst e else pure dst
    temporary (← initialHint e)
  if let [dst] := places then discard <| valueInto es.head! dst
  else publishTuple names places es yielding
  return places

private def chain (names : List Surface.Token) (v : Expr) : Read Unit := do
  let names := names.reverse
  let slots ← names.mapM fun n => writablePlace n.text
  let ty := (← typeOf slots.head!).getD "word"
  let simple := v matches .name _ | .literal .. | .boolean ..
  let rhs ← if ty == "word" && simple then word v else do valueInto v (← temporary ty)
  for (n, dst) in names.zip slots do effect n.toSite (if ty == "word" then "set" else "dup") [dst, rhs]
  if ty != "word" then effect v.site "clear" [rhs]

private def assign (token : Surface.Token) (fresh : Bool) (e : Expr) : Read Unit := do
  if fresh then discard <| bindInitial token none e
  else discard <| valueInto (← resultOperand e) (← writablePlace token.text)

def Statement.act (stmt : Statement) (site : Site) (parser : SyntaxContext) (words : Phrase)
    (h : Statement.parse parser words = .ok stmt) (resume : Read Unit) : Read Unit := do
  match stmt with
  | .locals xs => xs.forM localPlace
  | .aliases marker spans =>
    let calls := (← read).calls
    let leaf := fun (t : Surface.Token) =>
      {t with text := (fieldName? calls {t with role := marker.role} t.text).getD t.text}
    let mut seen : Surface.Frame.PlaceIndices := {}
    let parts := words.toArray
    for (start,n) in spans do
      let item := (parts.extract start (start+n)).toList
      let b ← liftM (Phrase.read (← syntaxContext) item (Surface.Frame.Logical.placeBinding Surface.Frame.valueExpression leaf))
      seen ← declareAlias seen b
  | .fieldLocals selector target =>
    let some ty ← nameType target.text | throw "expected a record place"
    for (field,ft) in ← liftM ((← read).source.environment.shapes.fields ty) do
      if let some key := fieldName? (← read).calls selector field then discard <| introduce key ft
  | .tuple names fresh es => discard <| Framed.tuple names fresh es
  | .chain names e => Framed.chain names e
  | .write target e op => Framed.write site ⟨words,parser,target,e,op,h⟩
  | .openedLocal token items e =>
    Framed.assign token true e
    items.forM namePlace
  | .assign token fresh e => Framed.assign token fresh e
  | .usingPlace item failureOnly fresh =>
    let token := item.first
    let owner ← match item.initial? with
      | some e =>
        if fresh then bindInitial token (← item.ty?.mapM localType) e
        else Framed.assign token false e *> name token.text
      | none => name token.text
    resume
    if failureOnly then handler site (effect token.toSite "drop" [owner])
    else register token.toSite ["drop",owner]
    return
  | .returnValues ok es => logicalExit site ok es
  | .leave ok es => authoredExit site ok es
  | .fields base start items => Framed.fields base start items
  | .join left right outcomes => joined site left right outcomes
  | .invoke e =>
    unless ← applyCall? e none do throw "expected a logical invocation"
  | .operation op suffix => routed site suffix (readOperation site op)
  | .guard conditions suffix => guardList conditions suffix
  | .goto dest => Framed.goto site dest
  | .cleanup op places =>
    for n in places do effect site op [← name n]
  | .transfer quit =>
    let some (stop, next, keep) := (← get).scope.loop | throw "control transfer outside a loop"
    closeTo keep
    Framed.goto site (if quit then stop else next)

  resume

def atom (words : Phrase) (resume : Read Unit := pure ()) : Read Unit := do
  let ctx ← if writtenExit words then authoredContext else syntaxContext
  let some first := words.head? | throw "empty statement"
  if let [op,key] := words then
    if op.val.text == "await" then
      let task ← observation (.name key.val.placeKey.unquoted)
      effect op.val.toSite "unpack" [task.ticket]
      for src in task.results do effect op.val.toSite "drop" [src]
      return ← resume
  match h : Statement.parse ctx words with
  | .error e => throw e
  | .ok stmt =>
    if ← handleReturn ctx words first.val.toSite stmt h then return ← resume
    if let .operation op _ := stmt then
      if !op.invokes && words.callOpening then
        if let .ok e := words.read ctx Surface.Frame.valueExpression then
          if ← applyCall? e none then return ← resume
    stmt.act first.val.toSite ctx words h resume

end Vive.Compiler.Correspondence.Framed
