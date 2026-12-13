-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.ByteTable
import Vive.Compiler.Correspondence.Framed.Sequences
import Vive.Compiler.Correspondence.Framed.Branches
import Vive.Compiler.Correspondence.Framed.Returns
import Vive.Compiler.Correspondence.Framed.Owners
import Vive.Surface.Frame.CallRole

namespace Vive.Compiler.Correspondence.Framed
open Surface (Expr Site)

def install (handler : String) : Read Unit :=
  modify fun s => {s with scope := s.scope.install handler}

def handler (site : Site) (body : Read Unit) : Read Unit := do
  let rescue ← label
  let body_ ← label
  goto site body_
  mark site rescue
  -- A handler can jump forward and be entered again on refusal.
  let past := (← get).pastLabel
  modify fun s => {s with pastLabel := true}
  body
  if ← fallsThrough then decline site
  modify fun s => {s with pastLabel := past}
  mark site body_
  install rescue

structure Publication where
  destination : String
  source : String
  moving : Bool

/-- Semantic writes happen in order after all the right-hand sides
    have been inspected. The move case consumes the saved resource. -/
def Publication.command (p : Publication) : Command :=
  if p.moving then .effect "move" [p.source, p.destination] .next
  else .effect "set" [p.destination, p.source] .next

private def publish (site : Site) (saved : List Publication) : Read Unit :=
  modify fun s =>
    let writes := saved.toArray.map (fun p => (site, p.command))
    {s with program := {s.program with commands := s.program.commands ++ writes}}

private def physical (site : Site) (ok : Bool) (items : List Output) : Read Unit := do
  let sig := (← read).source.signature
  let arm := if ok then sig.ok else sig.err
  let slots := arm.fields.filterMap fun raw =>
    if raw.startsWith "@" || raw.startsWith "%" then none else (raw.splitOn ":").head?
  let saved ← items.zipIdx.mapM fun (item, i) => do
    let some dst := item.target <|> slots[i]? | throw "missing exit place"
    match item.value with
    | .moved n =>
      let src ← name n
      let ty := ((← typeOf src) <|> sig.resultType dst).getD "word"
      let temp ← temporary ty
      effect site "move" [src, temp]
      return Publication.mk dst temp true
    | .scalar e =>
      let ty := ((← typeOf dst) <|> sig.resultType dst).getD "word"
      let temp ← temporary ty
      let src ← valueInto e temp
      return Publication.mk dst src (ty != "word")
  publish site saved
  finish site ok

private def initialValue (token : Surface.Token) (ty : String) (e : Expr) : Read Unit := do
  let key := token.text
  if let some items := Surface.Frame.ByteTable.initializer? (← read).calls ty e then
    let rows ← items.mapM fun e => do
      let some row := Surface.Frame.ByteTable.rowValue? e (← declaredType? e) | word e
      valueInto row (← temporary (← initialType "bytes" row))
    let home ← temporary
    effect token.toSite "set" [home,toString rows.length]
    let dst ← localStorage key ty
    effect token.toSite "slice.table" ([dst,home] ++ rows)
    nameLocal key dst false
    return
  let dst ← localStorage key (← initialType ty e)
  discard <| valueInto e dst
  nameLocal key dst false

private def localPlace (x : Local) : Read Unit := do
  let ctx ← read
  let ty := x.ty?.map ctx.calls.nominals.annotation <|> ctx.source.defaults.lookup x.token.text
  match x.initial with
  | none => discard <| introduce x.token.text (ty.getD "word")
  | some input =>
    let e ← resultOperand input
    if ctx.source.body.logical.isSome && x.ty?.isNone && !ctx.source.defaults.named.contains x.token.text then
      if ← applyCall? e (some [.binding x.token.text true]) then return
    initialValue x.token (← ty.elim (valueType e) pure) e

private def declareAlias (seen : Surface.Frame.PlaceIndices) (b : Surface.Frame.PlaceBinding) : Read Surface.Frame.PlaceIndices := do
  let ctx ← read
  let s ← get
  let cursor := Phrase.cursor (← syntaxContext) []
  let (indices,seen) ← b.capture seen s.scope.names.place fun position => do
    if let .literal _ n := position then return Surface.PlaceIndex.literal n
    let value ← coordinateInput (Surface.Frame.placeCoordinate cursor position)
    if ctx.source.body.logical.any (·.readOnly.contains value) then return Surface.PlaceIndex.saved value
    let saved ← temporary
    effect position.site "set" [saved,value]
    return Surface.PlaceIndex.saved saved
  bindPlaceNames b indices
  return seen

def namePlace (b : Surface.Frame.PlaceBinding) : Read Unit := do discard <| declareAlias {} b

private structure OctetTarget where
  row : Selected
  count : Nat
  coordinates : List String

/-- Save all selecting coordinates before evaluating the field subscript.
    The read side of a compound assignment uses the identical row. -/
private def holdArray (base : Expr) : Read (Expr × Option OctetTarget) := do
  let .field src tag := base | return (base,none)
  let some p ← selected? src | return (base,none)
  let some (.array count .octet) := (← read).calls.storageType? p.ty | throw "expected an indexed octet array"
  request p.root .edit
  let coords ← p.path.coordinates.mapM fun e => do
    let x ← hold e (← coordinateInput e) true
    return (x.saved,← savedIndex e x.saved)
  let some old := p.path.atIndices (coords.reverse.map Prod.snd) | throw "missing indexed receiver"
  return (.field old.val.rebuild tag,some ⟨p,count,coords.map Prod.fst⟩)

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
    select fun fmt => publishOctets site origin dest.row dest.coordinates "0" (toString dest.count) offset fmt value

private def write (site : Site) (origin : WrittenStore) : Read Unit := do
  let target := requested origin.target
  let e := origin.value
  if ← replaceCell? site origin then return
  let target := (← fixedLocation? target).getD target
  match target with
  | .index receiver at_ index =>
    let order := Surface.Frame.orderedField? receiver
    let (base,width) ← match order with
      | none => byteAccess receiver index.bytePosition?.isSome
      | some p => do
        let src := ((← byteProjection? p.source).map Prod.fst).getD p.source
        pure (.field src p.tag, if index.bytePosition?.isSome then 1 else p.layout.bytes)
    let offset := index.bytePosition?.getD index
    let (base,close) ← match base with
      | .field range@(.window ..) key => do
        let slot ← value (.unary (range.site.token "edit") range) (some (← temporary "mutbytes"))
        pure (Expr.field (.name (range.site.token slot)) key, some range.site)
      | _ => pure (base,none)
    let (base,packed) ← holdArray base
    let format := order.map (·.layout) <|> Surface.Frame.PackedLayout.access? base
    let endian ← order.mapM fun p => do hold p.order (← wordInput p.order) (mayWrite offset || mayWrite e)
    let held ← holdBefore offset (← coordinateInput offset) e
    let i ← byteOffset at_ held.saved width
    let rhs ← if let some op := origin.update then do
      let position ← if let some n := i.toNat? then pure (.literalAt offset.site n)
        else savedIndex (.name (offset.site.token i)) i
      let prior := match base,endian with
        | .field src tag, some ord =>
          let code := ord.saved.toNat?.elim (.name (tag.toSite.token ord.saved)) (Expr.literalAt tag.toSite)
          Expr.call tag.methodSuffix #[src,code]
        | _,_ => base
      let old := Expr.index prior at_ (if format.isSome then position.atByte else position)
      pure (Expr.binary op old e)
    else pure e
    let v ← (format.bind (·.precision)).elim (wordInput rhs) (floatPayload rhs)
    consumes (endian.toList ++ [held])
    let select := fun (write_ : String → Read Unit) => do
      let some fmt := format | throw "unknown byte layout"
      if let some ord := endian then packedOrder site fmt ord.saved write_
      else write_ fmt.raw
    if let some dest := packed then return ← writeArray site origin base dest i v select
    let (root,fields) ← address base
    if fields.isEmpty then
      effect site ((← carrier root) ++ ".store") [root, i, v] .propagate
    else
      withPackedPlace base true fun view op =>
        select fun layout => effect site op [view, i, layout, v] .propagate
    if let some end_ := close then effect end_ "drop" [root]
  | .field .. =>
    let (root, fields) ← address target
    request root .edit
    let rhs := origin.update.map (Expr.binary · target e) |>.getD e
    discard <| valueInto rhs (".".intercalate (root :: fields))
  | _ => throw "unsupported assignment target"

private def tuple (names : List Surface.Token) (fresh : Bool) (es : List Expr) : Read Unit := do
  if let [e] := es then
    if ← applyCall? e (some (names.map fun n => .binding n.text fresh)) then return
  unless names.length = es.length do throw "tuple assignment arity"
  if fresh then
    let slots ← es.mapM fun e => do
      let e ← resultOperand e
      if let some outputs ← applied? e none then
        let [out] := outputs | throw "expected one result in each tuple position"
        return out
      valueInto e (← temporary (← valueType e))
    for (n, src) in names.zip slots do nameLocal n.text src false
    return
  if let [n] := names then
    discard <| valueInto es.head! (← ensure n.text "word")
    return
  let places ← names.mapM (fun n => name n.text)
  let staged ← Tuple.prepare places es id fun n e _ ready => do
    if let some src := ready then return src
    let ty := (← typeOf n).getD "word"
    valueInto e (← temporary ty)
  for (n, src) in names.zip staged.val do
    let dst ← ensure n.text "word"
    let ty := (← typeOf dst).getD "word"
    if ty == "word" then effect n.toSite "set" [dst, src]
    else
      effect n.toSite "dup" [dst, src]
      effect n.toSite "clear" [src]

private def chain (names : List Surface.Token) (v : Expr) : Read Unit := do
  let names := names.reverse
  let existing ← names.findSomeM? fun n => nameType n.text
  let ty ← existing.elim (valueType v) pure
  let slots ← names.mapM fun n => ensure n.text ty
  let simple := v matches .name _ | .literal .. | .boolean ..
  let rhs ← if ty == "word" && simple then word v else do valueInto v (← temporary ty)
  for (n, dst) in names.zip slots do effect n.toSite (if ty == "word" then "set" else "dup") [dst, rhs]
  if ty != "word" then effect v.site "clear" [rhs]

private def assign (token : Surface.Token) (fresh : Bool) (e : Expr) : Read Unit := do
  let e ← resultOperand e
  if (← read).source.body.logical.isSome then
    if ← applyCall? e (some [.binding token.text fresh]) then return
  let declared ← if fresh then pure none else nameType token.text
  let ty ← match declared with | some t => pure t | none => valueType e
  if fresh then initialValue token ty e
  else discard <| valueInto e (← ensure token.text ty)

def Statement.act (stmt : Statement) (site : Site) (parser : SyntaxContext) (words : Phrase)
    (h : Statement.parse parser words = .ok stmt) : Read Unit := do
  match stmt with
  | .locals xs => xs.forM localPlace
  | .aliases spans =>
    let mut seen : Surface.Frame.PlaceIndices := {}
    let parts := words.toArray
    for (start,n) in spans do
      let item := (parts.extract start (start+n)).toList
      let b ← liftM (Phrase.read (← syntaxContext) item (Surface.Frame.Logical.placeBinding Surface.Frame.valueExpression))
      seen ← declareAlias seen b
  | .fieldLocals target =>
    let some ty ← nameType target.text | throw "expected a record place"
    for (field,ft) in ← liftM ((← read).source.environment.shapes.fields ty) do
      discard <| introduce field ft
  | .tuple names fresh es => Framed.tuple names fresh es
  | .chain names e => Framed.chain names e
  | .write target e op => Framed.write site ⟨words,parser,target,e,op,h⟩
  | .openedLocal token items e =>
    Framed.assign token true e
    items.forM namePlace
  | .assign token fresh e => Framed.assign token fresh e
  | .usingPlace item failureOnly fresh =>
    let token := item.token
    if item.ty?.isSome then localPlace item
    else if let some e := item.initial then Framed.assign token fresh e
    let owner ← name token.text
    if failureOnly then handler site (effect token.toSite "drop" [owner])
    else register token.toSite ["drop",owner]
  | .exit ok xs => physical site ok xs
  | .returnValues ok es => logicalExit site ok es
  | .fields base start items => Framed.fields base start items
  | .join left right outcomes => joined site left right outcomes
  | .invoke e =>
    unless ← applyCall? e none do throw "expected a logical invocation"
  | .operation op suffix => routed site suffix (perform site op)
  | .guard conditions suffix => guardList conditions suffix
  | .goto dest => Framed.goto site dest
  | .cleanup op places =>
    for n in places do effect site op [← name n]
  | .transfer quit =>
    let some (stop, next, keep) := (← get).scope.loop | throw "control transfer outside a loop"
    closeTo keep
    Framed.goto site (if quit then stop else next)

/-- The reader labels a propagated refusal when it builds the exit block. -/
private def sourceInstruction (row : Site × Command) : Source.Instruction :=
  match row.2 with
  | .effect "call" args (.otherwise "(ordinary refusal)") => (Command.effect "call" args .propagate).instruction
  | cmd => cmd.instruction

private def valueCall? (ctx : SyntaxContext) (words : Phrase) (op : Operation) (suffix : Suffix) :
    Read (Option Expr) := do
  let c ← read
  if !ctx.logical || !(op.policy matches .infer) then return none
  unless suffix matches .edge .next | .edge .propagate do return none
  if op.target.contains '[' then
    if let .ok e := words.read ctx Surface.Frame.valueExpression then
      if e.indexedMethodCall then return some e
  let target := resolveTarget c op.target
  let some sig := c.calls.find? (Source.Targets.name target) | do
    let first :: dot :: _ := words | return none
    unless dot.val.text == "." do return none
    let i := 2 * ((Source.Targets.name op.target).splitOn ".").length - 1
    unless Surface.Frame.writtenReceiverArguments words.tokens.toArray i do return none
    unless (← callee? (first.val.toSite.token op.target)).isSome do return none
    return some (← liftM (words.read ctx Surface.Frame.valueExpression))
  match Surface.Frame.argumentRole (words.cursor ctx) sig false with
  | .frame => return none
  | .tuple names =>
    let st ← get
    let (direct, vacantOutputs?) := Surface.Frame.directTuple st.singleVisit st.types (names.map st.scope.names.place)
      st.vacantOutputs? fun used => Surface.Frame.VacantOutputs.scan used c.source.signature
        st.program.locals (fun (name, ty) => if ty.contains '=' then none else some name)
        st.program.commands sourceInstruction
    modify fun s => {s with vacantOutputs?}
    if direct then return none
  | .expression | .result => pure ()
  return some (← liftM (words.read ctx Surface.Frame.valueExpression))

def atom (words : Phrase) (last := false) : Read Unit := do
  let ctx ← syntaxContext
  let some first := words.head? | throw "empty statement"
  if last && ctx.exits?.any (·.success == [Surface.Frame.anonymousResult]) then
    let c ← read
    let direct := fun name => pure (c.calls.find? (Source.Targets.name (resolveTarget c name)))
    let member := fun t => do return (← callee? t).map (·.signature)
    let role ← Surface.Frame.callRole? (words.cursor ctx) c.source.environment.shapes c.calls
      (some words.length) direct member
    if role matches some .result then
      let e ← liftM (words.read ctx Surface.Frame.resultOperand)
      return ← logicalExit first.val.toSite true [e]
  match h : Statement.parse ctx words with
  | .error e => throw e
  | .ok stmt =>
    if ← handleReturn ctx words first.val.toSite stmt h then return
    if let .operation op suffix := stmt then
      if let .edge route := suffix then
        if ← localWindowCall? first.val.toSite words op route then return
      if let some e ← valueCall? ctx words op suffix then
        if ← applyCall? e none then return
    stmt.act first.val.toSite ctx words h

end Vive.Compiler.Correspondence.Framed
