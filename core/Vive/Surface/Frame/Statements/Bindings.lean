-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Membership
import Vive.Analysis.NameIndex
import Vive.Source.Delimited
import Vive.Surface.Frame.ByteTable
import Vive.Surface.Frame.Arguments
import Vive.Surface.Frame.Expressions.Lower
import Vive.Surface.Frame.LocalSyntax
import Vive.Surface.Frame.Logical.Parameters
import Vive.Surface.Frame.PlaceBinding
import Vive.Surface.Frame.TupleColumns

/-! Bind places, stage values in source order and publish assignments and procedure exits. -/
namespace Vive.Surface.Frame.Statements

private def declareAlias (seen : PlaceIndices) (b : PlaceBinding) : Compile PlaceIndices := do
  let s ← get
  let (indices,seen) ← b.capture seen s.path savePlaceIndex
  bindPlaceNames b indices
  return seen

def namePlace (b : PlaceBinding) : Compile Unit := do discard <| declareAlias {} b

/-- Inspect the value of an expression body without emitting its operations. -/
def expressionType (s : State) : Except String String := do
  let read : Compile String := do
    s.logical.openings.forM namePlace
    expect "<indent>"
    expect "return"
    let expr ← syntaxP valueExpression
    let hint ← Expressions.bindingHint true expr
    let env ← get
    env.calls.expressionResult env.path hint expr fun t args => do
      let some call ← resolveCall? t args | return none
      return some (call.target.text,(← call.operands).toList)
  return (← Pass.finish read s).1

def nameFields : Compile Unit := do
  let marker ← take
  let mut seen : PlaceIndices := {}
  repeat
    let s ← get
    let leaf := fun (field : Token) => (s.role? {field with role := marker.role}).getD field
    seen ← declareAlias seen (← syntaxP (Logical.placeBinding valueExpression leaf))
    if !(← accept ",") then break
  expect ";"

/-- The initializer sees the enclosing bindings and can fill the vacant slot. -/
private def initialValue (n : Token) (ty : String) (e : Expr) : Compile String := do
  let dst ← if let some items := ByteTable.initializer? (← get).calls ty e then do
      let rows ← items.mapM byteTableRow
      let home ← freshWord
      emit n.toSite ["set",home,toString rows.length]
      let dst ← localStorage n ty
      emit n.toSite (["slice.table",dst,home] ++ rows)
      pure dst
    else do
      let dst ← localStorage n ((← get).initialType ty e)
      expressionTo dst e
      pure dst
  nameLocal n dst false
  return dst

def shareInitial (first : Token) (slot ty : String) (rest : List Token) : Compile Unit := do
  for n in rest do discard <| initialValue n ty (.name (first.toSite.token slot))

private def bindInitial (n : Token) (ty : Option String) (input : Expr) (rest : List Token := []) : Compile String := do
  let e ← prepareSelection input
  if ty.isNone then
    if let some slots ← bindCall? #[.bind n true] e then return slots[0]!
  let ty ← ty.elim (bindingType e) pure
  let slot ← initialValue n ty e
  shareInitial n slot ty rest
  return slot

/-- Resolve authored origins before installing a local that may shadow a name.
    Inferred types already refer to physical slots. -/
def localType (s : State) (raw : String) :=
  let ty := s.calls.nominals.annotation raw
  if ty.contains '@' then mapAnchors ty s.path else ty

def localPlaces (compact := false) : Compile Unit := do
  unless compact do expect "let"
  if (← peek).text == ".." then
    let gap ← take
    let target ← name
    expect ";"
    let some ty ← nameType target.text | problem target "expected a typed record place"
    for (field,ft) in ← liftM ((← get).shapes.fields ty) do
      if let some t := (← get).role? {gap with text := field} then
        discard <| declare t ft
    return
  repeat
    let group ← syntaxP (localGroup compact)
    let ty := group.ty?.map (localType (← get))
    if let some input := group.initial? then
      if group.capture then
        let value := match input with | .propagate _ e => e | e => e
        let path ← hostPath? value
        unless path.any (fun p => p.type matches .host _ | .hostSlice _) do
          let n := group.first.text
          problem group.first s!"view binds a host record or slice. Use '{n} :=' for a value or 'view, {n} :=' for two destinations."
      discard <| bindInitial group.first ty input group.rest
    else
      if (← peek).text == "=" then
        problem group.first "'let' declares vacant storage. To initialize here, remove 'let' and use ':='."
      let context := (← get).placeTypes
      for n in group.first :: group.rest do
        let expected := ty <|> (context.lookup n.text).map (localType (← get))
        discard <| declare n (expected.getD "")
    if !(← accept ",") then break
    if compact then problem (← peek) "a typed binding takes one initializer. Use separate bindings for distinct values"
  expect ";"

private def returnName (token : String) := (Source.splitFields token ':').head!

/-- Prepare each lookup only if the return uses that form. Keep the thunks
    outside the loop so specializing a lookup cannot rebuild it per argument. -/
@[noinline] private def positionalPlaces (exit_ : Source.Exit) := Thunk.mk fun _ =>
  (exit_.fields.filterMap fun token =>
    if Source.hasMarker token '@' || Source.hasMarker token '%' then none else some (returnName token)).toArray

/-- A field group can contribute additional names when expanded. -/
@[noinline] private def namedPlaces (sig : Source.Signature) (exit_ : Source.Exit) :
    Thunk (Analysis.NameIndex Bool) := Thunk.mk fun _ =>
  let names := (exit_.tokens sig.entry).map returnName
  if names.any (Source.hasMarker · '%') then ⟨fun _ => true⟩
  else Analysis.withMembers names.length names fun has => ⟨has⟩

/-- A returned scalar is copied; a move explicitly consumes its origin. Stage
    each RHS before publishing to the frame, including retained places. -/
def returns (site : Site) : Compile Unit := do
  let arm ← take
  unless arm.text == "ok" || arm.text == "err" do problem arm "expected return ok or return err"
  let sig := (← get).signature
  let mut writes : Array (String × String × Bool) := #[]
  if (← accept "(") && !(← accept ")") then
    let exit_ := if arm.text == "ok" then sig.ok else sig.err
    let positional := positionalPlaces exit_
    let available := namedPlaces sig exit_
    let mut written : Std.HashSet String := {}
    repeat
      let t ← peek
      let dst ← if (← peekAt 1).text == "=" then do
        let n ← name
        expect "="
        unless available.get.get n.text do
          problem n s!"{n.text} is not present on the {arm.text} exit"
        pure n.text
      else match positional.get[writes.size]? with
        | some n => pure n
        | none => problem t s!"no positional place on the {arm.text} exit"
      let (duplicate,next) := written.containsThenInsert dst
      if duplicate then problem t s!"duplicate return destination '{dst}'"
      written := next
      let (tmp,consume) ← if let some source ← syntaxP movedOutput? then do
        let src ← resolveOperand source
        let ty := ((← placeType src) <|> sig.resultType dst).getD ""
        let tmp ← freshSlot ty
        emit t.toSite ["move",src,tmp]
        pure (tmp,true)
      else do
        let ty := ((← placeType dst) <|> sig.resultType dst).getD "word"
        let tmp ← freshSlot ty
        expressionInto tmp
        pure (tmp,ty != "word")
      writes := writes.push (dst,tmp,consume)
      if ← accept ")" then break
      expect ","
  expect ";"
  for (dst,tmp,moving) in writes do
    emit site (if moving then ["move",tmp,dst] else ["set",dst,tmp])
  closeTo 0 (arm.text == "err")
  emit site ["return",arm.text]

/-- A word that is still in its original place at publication can be
    read directly. Preserve every earlier operand that a later expression
    can edit and every word an earlier publication can overwrite. -/
private def readyWord? (dst : String) (e : Expr) (later : Bool)
    (published : Std.HashSet String) : Compile (Option String) := do
  if (← placeType dst).any (· != "word") then return none
  match e with
  | .name t =>
    let src ← resolveOperand t
    if later || published.contains src || (← get).types[src]? != some "word" then return none
    return some src
  | .literal t n =>
    if n > wordMax then problem (t.token "") "integer does not fit in a word"
    return some (toString n)
  | .unary { text := "..", .. } (.literal _ 0) => return some "0"
  | .boolean _ v => return some (if v then "1" else "0")
  | _ => return none

private def stagePlace (dst : String) (e : Expr) (single exit_ later : Bool) : Compile String := do
  -- A sole result can transfer a taken input in its original slot.
  -- In a tuple, a move must still vacate its source before later reads.
  if exit_ then
    let scope ← get
    let source? := match e with
      | .name src => some src
      | _ => if single then movedField? scope.path e else none
    if let some src := source? then
      if (← resolveOperand src) == dst then return ← hold e dst later
  let slot := (← get).calls.resultPlace ((← placeType dst).getD "word")
  let place ← if single || slot.direct then pure dst else freshSlot slot.ty
  expressionTo place e
  -- Loans open in the result slot. On implicit refusal, undo a new
  -- grant unless the failure exit keeps it. A handler owns its cleanup.
  if !single && slot.direct && (← get).recoveryLabel.isNone &&
      !(← get).logical.failure.contains dst then
    closeOnExit e.site ["drop",dst] false
  return place

private def stageRow (destinations : List String) (values : List Expr) (exit_ : Bool) :
    Compile (Array (String × String)) := Observe.group do
  let single := destinations.length == 1
  let distinct := single || Vive.allDistinct destinations
  let prepare := do
    if !single && distinct then
      if let some slots ← Expressions.evaluator.lendResults? (some destinations) values then
        return slots.map fun dst => (dst,dst)
    let mut edits := values.countP mayEdit
    let mut staged := #[]
    let mut published := {}
    for (dst,e) in destinations.zip values do
      if mayEdit e then edits := edits - 1
      let later := edits != 0
      let held ← if !single && distinct then readyWord? dst e later published else pure none
      let src ← match held with
        | some value => pure value
        | none => stagePlace dst e single exit_ later
      staged := staged.push (dst,src)
      if src != dst then published := published.insert dst
    return staged
  if single then prepare else Expressions.stageOperands prepare

private def publishOne (site : Site) (dst src : String) : Compile Unit := do
  if dst != src then
    emit site (if (← placeType dst) == some "word" then ["set",dst,src] else ["move",src,dst])

private def resultOperands (site : Token) (first : Expr) (names : List String) : Compile (Array Expr) := do
  let mut es := #[first]
  while ← accept "," do es := es.push (← syntaxP resultOperand)
  expect ";"
  let some supply := resultRange? es.toList names.length | return es
  return (← expandRange site es.toList names rangeArgument fun _ => supply).toArray

/-- Close the lexical owners before clearing the scalar slots consumed on this exit. -/
def closeExit (site : Site) (exits : LogicalExits) (failing := false) : Compile Unit := do
  closeTo 0 failing
  for n in (if failing then exits.clearFailure else exits.clearSuccess) do emit site ["clear",n]

/-- A resident worker relays an enclosing exit through its successful
    return. Missing indices and local refusals keep their usual edge. -/
def finishExit (site : Site) (ok : Bool) (values : List String) (editor? : Option EditTarget) : Compile Unit := do
  closeExit site (← get).logical (!ok)
  if let some editor := editor? then
    let arm := EditExit.leave ok (!values.isEmpty)
    modify fun s => {s with editor? := some (editor.leaving arm)}
    emit site (["return",editor.place,arm.tag] ++ values)
  else emit site ["return",if ok then "ok" else "err"]

def logicalExit (t : Token) (local_ := false) : Compile Unit := do
  let s ← get
  let editor? := if local_ then none else s.editor?
  let exits := (editor?.map (·.owner)).getD s.logical
  let failing := t.text == "fail"
  let roles := if failing then exits.failure else exits.success
  let bare ← accept ";"
  let destinations ← if bare then pure [] else
    editor?.elim (pure roles) (fun e => (e.types (!failing)).mapM fun ty => freshSlot (s.calls.resultPlace ty).ty)
  unless bare do
    let first ← syntaxP resultOperand
    let forwarded ← if (← peek).text == ";" && destinations.length != 1 then
      bindCall? (destinations.toArray.map Expressions.Destination.place) first (exits.canComplete (!failing) 1)
      else pure none
    if forwarded.isSome then
      expect ";"
    else
      let args ← resultOperands t first roles
      let values := exits.complete (!failing) args.toList
      unless destinations.length == values.length do problem t s!"expected {destinations.length} return values"
      for (dst,src) in ← stageRow destinations values true do publishOne t.toSite dst src
  finishExit t.toSite (!failing) destinations editor?

/-- Capture outer places before an arm can shadow them. A discard acquires
    its physical slot and type from the first yielded row. -/
def tuplePlace (n : Token) : Compile (Option String) :=
  if n.text == "_" then pure none else some <$> writablePlace n

def tupleValues (names : Array Token) (declaration : Bool) (places : Array (Option String) := #[]) :
    Compile (Array String) := do
  let start ← peek
  let mut exprs := #[]
  if let some values ← syntaxP (eachOperands? names.size) then
    expect ";"
    exprs := values
  else
    let first ← syntaxP resultOperand
    if (← peek).text == ";" then
      let targets : Array Expressions.Destination := if places.isEmpty then
          names.map fun n => if n.text == "_" then .temporary else .bind n declaration
        else places.map (·.elim .temporary .place)
      if let some slots ← bindCall? targets first then
        expect ";"
        return slots
    exprs ← resultOperands names[0]! first (names.toList.map tupleRole)
  unless exprs.size == names.size do problem start s!"expected {names.size} tuple values, found {exprs.size}"
  if declaration then return ← declareTuple names exprs
  let destinations ← names.mapIdxM fun i n => do
    let place ← if places.isEmpty then tuplePlace n else pure places[i]!
    if let some dst := place then return dst
    freshSlot (← bindingType exprs[i]!)
  if let #[dst] := destinations then expressionTo dst exprs[0]!
  else
    for n in names, (dst,src) in ← stageRow destinations.toList exprs.toList false do
      publishOne n.toSite dst src
  return destinations

/-- A chained assignment evaluates its value once. The rightmost place receives
    it first after successful evaluation. The refusal continuation sees no chained writes. -/
def assignLocals (first : Token) : Compile Unit := do
  if ← accept ":=" then
    discard <| bindInitial first none (← syntaxP valueExpression)
    return ← expect ";"
  expect "="
  let mut targets := #[first]
  while placeName (← peek).text && (← peekAt 1).text == "=" do
    targets := targets.push (← name)
    expect "="
  let e ← prepareSelection (← syntaxP valueExpression)
  if targets.size == 1 then
    let dst ← writablePlace first
    if (← Expressions.evaluator.application? e none (some dst)).isNone then expressionTo dst e
  else
    targets := targets.reverse
    let destinations ← targets.mapM fun n => writablePlace n
    let ty := (← placeType destinations[0]!).getD "word"
    let simple := e matches .name _ | .literal .. | .boolean ..
    let value ← if ty == "word" && simple then expressionValue e else do
      let staged ← freshSlot ty
      expressionTo staged e
      pure staged
    for (n,dst) in targets.zip destinations do
      emit n.toSite [if ty == "word" then "set" else "dup",dst,value]
    if ty != "word" then emit e.site ["clear",value]
  expect ";"

def assignOpened? : Compile Bool := do
  let some (root,fields) ← syntaxP (Logical.openingBefore? ":=") | return false
  assignLocals root
  fields.forM namePlace
  return true

/-- Parse the place after `using` or `using on fail`. The caller registers
    cleanup only once the initializer or assignment has succeeded. -/
def scopedPlace : Compile Token := do
  let place ← name
  let ty := (← syntaxP localAnnotation).map (localType (← get))
  if ty.isSome || (← peek).text == ":=" then
    expect ":="
    let dst ← bindInitial place ty (← syntaxP valueExpression)
    expect ";"
    return {place with text := dst}
  if (← peek).text == "=" then assignLocals place else expect ";"
  return place

end Vive.Surface.Frame.Statements
