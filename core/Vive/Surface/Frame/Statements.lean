-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Closure
import Vive.Surface.Frame.Expressions
import Vive.Surface.Frame.Open
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.Statements.Bindings
import Vive.Surface.Frame.Statements.BlockValue
import Vive.Surface.Frame.Statements.Tasks

/-! Elaborate procedure bodies. A lexical block joins structured control,
    typed place bindings, calls, match arms and refusal handlers. -/
namespace Vive.Surface.Frame

open Expressions (mark jump)
open Statements

private def continuation (op : Operation) : Compile (List String) := do
  if ← accept "?" then return ["?"]
  if ← accept "or" then
    let site ← peek
    expect "retry"
    let some target := (← get).retryLabel | problem site "retry target outside a retry block"
    return ["else",← recoveryTarget target]
  if ← accept "else" then return ["else",← op.refusal (← readLabel).text]
  if ← accept "->" then
    let mut labels := #[(← readLabel).text]
    while ← accept "," do labels := labels.push (← readLabel).text
    return "->" :: labels.toList
  return []

/-- Both cleanup spellings take places in order. A declared procedure named
    clear or drop has already resolved to a call before this expansion. -/
private def cleanupPlaces (site : Site) (op : String) (places : List String) : Compile Unit := do
  expect ";"
  for place in places do emit site [op,place]

private def readCleanup (t : Token) : Compile Unit := do
  discard take
  let mut places := #[]
  repeat
    places := places.push (← resolveOperand (← name))
    if !(← accept ",") then break
  cleanupPlaces t.toSite t.text places.toList

private def operation : Compile Unit := do
  let op ← Expressions.evaluator.operationHead
  if let .single site (name :: places) none := op then
    if ["drop","clear"].contains name && places.length > 1 then
      return ← cleanupPlaces site name places
  if ← accept "either" then
    expect ";"
    let next ← freshLabel
    op.branch next next
    mark op.site next
  else
    let suffix ← continuation op
    expect ";"
    op.dispatch suffix

private def installRecovery (label : String) : Compile Unit :=
  modify fun s => {s with recoveryLabel := some ⟨label,s.mark⟩}

private def State.bodyRows (s : State) : RefusalBody :=
  ⟨s.lines,s.matchGuards,(s.observed.map (·.toOperandSpans)).getD {}⟩

private def State.setRows (s : State) (rows : RefusalBody) : State :=
  {s with lines := rows.lines, matchGuards := rows.guards,
          observed := s.observed.map fun o => {o with toOperandSpans := rows.spans}}

private def State.appendHandler (s : State) (h : RefusalBody) : State :=
  let offset := s.lines.size
  let guards := h.guards.fold (fun gs i rows => gs.insert (offset+i) rows) s.matchGuards
  {s with lines := s.lines ++ h.lines, matchGuards := guards,
          observed := s.observed.map fun o => {o with toOperandSpans := o.toOperandSpans.appendAt h.spans offset}}

/-- Lower the body before installing its handler so its own failures
    reach the enclosing scope. No success path jumps over the body. -/
private def recoveryHandler (site : Site) (body : Compile Unit) : Compile Unit := do
  let handler ← freshLabel
  let past := (← get).pastLabel
  let saved ← modifyGet fun s => (s.bodyRows, {s.setRows {} with pastLabel := true})
  mark site handler
  body
  if ← fallsThrough then emitFailure site
  modify fun s => {s.setRows saved with pastLabel := past, handlers := s.handlers.push s.bodyRows}
  installRecovery handler

private def bindStaticBytes (t : Token) : Compile Unit := do
  discard take; discard take
  let symbol ← name
  let binding ← if ← accept "as" then name else pure symbol
  let data := symbol.operandName.unquoted.text
  unless Identifier.valid data do problem t "static bytes requires a data symbol"
  expect ";"
  discard <| declare binding "bytes" (some data)

private def usingPlace (t : Token) (closure : Compile Token) (resume : Compile Unit := pure ()) : Compile Unit := do
  discard take
  let failureOnly := (← peek).text == "on" && (← peekAt 1).text == "fail"
  if failureOnly then discard take; discard take
  let place ← if Closure.stored (← get).cursor then closure else scopedPlace
  resume
  let action := ["drop",← resolveOperand place]
  if failureOnly then recoveryHandler t.toSite (emit place.toSite action)
  else closeOnExit place.toSite action

private def readHandler (t : Token) (statement : Compile Unit) : Compile Unit := do
  discard take; discard take
  if ← accept "goto" then
    let label ← readLabel
    expect ";"
    installRecovery label.text
  else recoveryHandler t.toSite (scopedBody statement)

/-- An inline refusal handler covers one evaluation. Resume the parent before
    installing refusal cleanup so a later refusal reaches the parent. -/
private def fallback (t : Token) (statement : Compile Unit) (closure : Compile Token) : Compile Unit := do
  let recoveryLabel := (← get).recoveryLabel
  readHandler t statement
  let resume : Compile Unit := modify fun s => {s with recoveryLabel}
  let first ← peek
  if first.text == "using" && (← peekAt 1).text == "on" && (← peekAt 2).text == "fail" then
    usingPlace first closure resume
  else statement *> resume
  expect "<dedent>"

private def retryBlock (t : Token) (block : Compile Unit) : Compile Unit := do
  discard take
  let again ← freshLabel
  let outer := (← get).retryLabel
  mark t.toSite again
  modify fun s => {s with retryLabel := some ⟨again,s.mark⟩}
  block
  modify fun s => {s with retryLabel := outer}

private def withBlock (contents block : Compile Unit) : Compile Unit := do
  discard take
  if ← accept "ambient" then
    let outer := (← get).ambientArithmetic
    modify fun s => {s with ambientArithmetic := true}
    block
    modify fun s => {s with ambientArithmetic := outer}
    return
  openPlace contents

/-- Borrowed inputs have separate permissions for descriptor and contents.
    Other unmarked inputs preserve the caller's slot. -/
private def inputModes (s : State) (l : LogicalExits) : LogicalExits :=
  let scalar := fun n =>
    let ty := s.types.getD n ""
    ["word","bool"].contains ty || s.shapes.fixedInteger ty
  let retained := fun n =>
    let ty := s.types.getD n ""
    ty == "word" || ty == "bool" || !(s.calls.storageType? ty).any (·.isBorrowed)
  {l with readOnly := l.readOnly.filter retained
          clearSuccess := l.clearSuccess.filter scalar
          clearFailure := l.clearFailure.filter scalar}

private def checkResultDefaults (s : State) (l : LogicalExits) : Compile Unit := do
  if l.resultDefaults.isEmpty then return
  let names := l.success.drop (l.success.length - l.resultDefaults.length)
  for name in names, n in l.resultDefaults do
    let ty := s.types.get! name
    let resolved := Core.TypeExpr.builtinAtom ty <|> s.calls.storageType? (s.calls.nominals.resolve ty)
    unless (resolved.bind Core.Ty.intDomain?).any (·.contains n) do
      let site := Site.atPosition l.declaration.number l.declaration.column
      problem (site.token name) s!"default {n} for '{name}' requires an integer result in range"

private def compileBody (contents : Compile Unit) : Compile Unit := do
  let s ← get
  let l := inputModes s s.logical
  modify fun st => {st with logical := l}
  let start := (← peek).toSite
  if !l.clearFailure.isEmpty then
    let label ← freshLabel
    modify fun s => {s with failureLabel := label}
  checkResultDefaults s l
  l.openings.forM namePlace
  contents; expect "<eof>"
  if ← fallsThrough then
    closeExit start l
    emit start ["return","ok"]
  for handler in (← get).handlers do modify (·.appendHandler handler)
  for (chain,target) in (← get).cleanupBodies do
    for (label,step) in chain do
      mark step.site label
      emit step.site step.words
    emit start (if target.isEmpty then ["return","err"] else ["jump",target])
  let st ← get
  if !l.clearFailure.isEmpty && st.lines.any (fun line => line.words.getLast? == some st.failureLabel) then
    mark start st.failureLabel
    for n in l.clearFailure do emit start ["clear",n]
    emit start ["return","err"]
  for (site,label) in (← get).faults do
    mark site label
    emit site ["fault"]

mutual
  private partial def statement : Compile Unit := do
    refreshSelections
    let t ← peek
    let nextToken ← peekAt 1
    let next := nextToken.text
    let cursor := (← get).cursor
    let binding := localHead cursor next
    let closure := Closure.read (compileBody contents)
    let projected := Logical.Updates.writesPlace cursor t.text next
    if !projected && matchValueHead cursor binding then valueMatch t block
    else if Closure.starts cursor binding then discard closure
    else if binding matches .typed _ then localPlaces true
    else if next == ":" then
      let n ← readLabel
      expect ":"
      unless ← accept ";" do
        problem t "end a jump label's line at ':'. Use ':=' to initialize a typed local."
      let s ← get
      let aliases := s.projections.toList ++ s.bindings.toList.filter (fun (source,place) => source != place && !source.startsWith "#")
      let labels := (n.text,aliases) :: s.labelPlaces
      let tasks := if s.observations.isEmpty then [] else
        aliases.filterMap fun (name,key) => s.observations[key]?.map (name,·)
      let duties := if s.closing.isEmpty && tasks.isEmpty then s.labelDuties else
        let actions := s.closing.map fun step => (step.onSuccess,step.words)
        (n.text,⟨actions,tasks⟩) :: s.labelDuties
      set {s with pastLabel := true, labelPlaces := labels, labelDuties := duties}
      mark n.toSite n.text
    else if ["read","write"].contains t.text &&
        placeWord next && (← peekAt 2).text == "[" then fieldSequence
    else if binding matches .tuple then tupleAssign t block
    else if t.text == "place" && (next == ".." || placeWord next) then nameFields
    else if projected || (binding matches .store) then store (storeMatch t.toSite block)
    else if next == ":=" || next == "=" then assignLocals (← name)
    else if (← assignOpened?) then pure ()
    else if ["drop","clear"].contains t.text && next != "(" then readCleanup t
    else if t.text == "yield" then
      discard take
      yieldValue t
    else if Logical.Layout.Line.exitWord t.text then
      logicalExit (← take)
    else if t.text == "goto" && next != "(" then
      discard take; let n ← readLabel; expect ";"; jump t.toSite n.text
    else if t.text == "guard" then guardEdges
    else if t.text == "static" && nextToken.operandName.text == "bytes" then bindStaticBytes t
    else if t.text == "edit" && placeWord next then discard closure
    else if t.text == "let" && next != "(" then localPlaces
    else if t.text == "using" && next != "(" then usingPlace t closure
    else if t.text == "on" && next == "fail" then readHandler t statement
    else if t.text == "or" && next == "<indent>" then fallback t statement closure
    else if t.text == "match" && !(next == "(" && t.endColumn == (← peekAt 1).column) then
      readMatch t block
    else if t.text == "case" && next != "(" then
      problem t "case must be inside match"
    else if t.text == "await" && placeWord next then Tasks.await t
    else if t.text == "scope" && next == "<indent>" then Tasks.scope t statement block
    else if t.text == "retry" then retryBlock t block
    else if t.text == "with" then withBlock contents block
    else if t.text == "<indent>" then block
    else if t.text == "{" || t.text == "}" then
      problem t "use indentation for blocks. Indent a standalone block under 'scope'."
    else if ← structured? t block itemBody then pure ()
    else
      if let some call ← logicalCall? then return ← callStatement call
      operation

  private partial def contents : Compile Unit := do
    expect "<indent>"
    while !(← accept "<dedent>") do
      let t ← peek
      if t.text == "<eof>" then problem t "expected the end of the block"
      statement

  private partial def itemBody (fields : List PlaceBinding) : Compile Unit := scopedBody do
    fields.forM namePlace
    filteredBody contents

  private partial def block : Compile Unit := scopedBody contents
end

private def initial (path : String) (file : Option String) (declaration : Source.Declaration)
    (body : Body) (shapes : RecordShapes) (calls : Callables)
    (groupFormals : List Source.Formal) (placeTypes : PlaceTypes) (tables : Tables)
    (observe : Bool) (codes : Codes) : State :=
  let ⟨tokens,logical⟩ := body
  let proc := declaration.procedure.get!
  let (calls,shapes) := calls.enter proc.name shapes
  let signature := proc.frame
  let formals := signature.formals ++ groupFormals
  let scope := Std.HashSet.ofList (formals.map (·.name))
  -- The signature keeps the alias. In the body, use a numeric parameter
  -- directly when the alias resolves to it in this declaration's scope.
  let localType := fun (ty : String) =>
    if shapes.procedure?.isNone || calls.aliasScope.isNone || ty.back != '>' then ty else
    match calls.storageType? ty with
    | some (.var n) => if shapes.scalarParam n then n else ty
    | _ => ty
  let types := signature.withTypes fun typeOf =>
    Std.HashMap.ofList (formals.filterMap fun f => (typeOf f).map fun ty => (f.name,localType ty))
  let reserved := tokens.foldl (fun names t =>
    let word := symbolText t
    if Lexer.letter (Lexer.byteAt word 0) || word == "[" then names.insert word else names) scope
  let values := calls.valueNames? shapes logical.qualifier
  let values? := if shapes.usesSelectors reserved then shapes.withSelections values types {} else values
  {
    cursor := {
      path,tokens,placeNames := scope,placeVisible := calls.placeVisible
      values?
      encoding? := shapes.encoding? calls
      typeName? := calls.typeName? (Dimension.declared codes)
      scalarEndpoint? := shapes.scalarEndpoint? calls
    }
    procedure := proc.name
    ambientArithmetic := logical.arithmetic.ambient
    signature,file,types,scope,reserved,logical,shapes,calls,tables,codes,placeTypes
    observed := if observe then some {} else none}

/-- Lexical elaboration names each operand and continuation before Core
    resolves storage, selects workers or assigns instruction positions. -/
def elaborate (path : String) (file : Option String) (declaration : Source.Declaration)
    (body : Body) (shapes : RecordShapes := {}) (calls : Callables := {})
    (groupFormals : List Source.Formal := []) (placeTypes : PlaceTypes := {}) (tables : Tables := {}) (observe := false)
    (codes : Codes := {}) : Except String State := do
  let st := initial path file declaration body shapes calls groupFormals placeTypes tables observe codes
  let (_,s) ← Pass.finish (compileBody contents) st.physicalBindings
  return s

/-- All operation semantics, slot lifetimes and entry/exit obligations are
    checked by ordinary Core admission after this structured body is lowered. -/
def lower (path : String) (file : Option String) (declaration : Source.Declaration)
    (body : Body) (shapes : RecordShapes := {}) (calls : Callables := {})
    (groupFormals : List Source.Formal := []) (placeTypes : PlaceTypes := {}) (tables : Tables := {}) (codes : Codes := {}) : Except String (Array Source.Declaration) := do
  let s ← elaborate path file declaration body shapes calls groupFormals placeTypes tables (codes := codes)
  return #[s.procedureBody declaration] ++ s.helpers

namespace Logical

def bodyCalls (calls : Callables) (sites : Array RowOrigin) : Callables :=
  if sites.isEmpty then calls else {calls with bodySites := sites}

/-- Static fields, code selections and expressions share the procedure's lexical types. -/
def Header.collections (h : Header) (codes : Codes) (shapes : RecordShapes) (calls : Callables)
    (types := calls.nominals) (names := h.headers.defaults.parameters.foldl TypeNames.erase types) : Family.Scope :=
  let codes := CodeScope.withTypes codes names
  let codes := if calls.definitions.isEmpty then codes else {codes with definition? := calls.scopeAt?}
  let parameter? := fun site n =>
    if (h.binders.lookup n).any (fun decl => sameScope calls.bodySites decl site) then some n else none
  {wrapping := (h.declaration.wordArithmetic.getD h.arithmetic).word == .wrapping,
   codes, record? := shapes.lookup?, typeAt? := StaticWord.resolve types codes.definition? calls.contains parameter?}

/-- Type a private expression with the same lexical inputs, member
    selections and operand rules as its eventual body. -/
def Header.inferExpression (h : Header) (path : String) (shapes : RecordShapes)
    (calls : Callables) (tables : Tables) (codes : Codes) : Except String String := do
  let scope := h.collections codes shapes calls
  let body ← h.expressionBody path scope
  let st := initial path h.declaration.header.file h.declaration ⟨body,h.exits⟩
    shapes calls [] h.headers.defaults.forBody tables false scope.codes
  Statements.expressionType st

def lower (path : String) (file : Option String) (h : Header) (source : String)
    (firstLine : Nat) (shapes : RecordShapes) (calls : Callables)
    (framePlaces : String → List Source.Formal := fun _ => []) (tables : Tables := {}) (codes : Codes := {})
    (sites : Array RowOrigin := #[]) : Except String (Array Source.Declaration) := do
  let procedure := h.declaration.procedure.get!
  let sig := procedure.frame
  let localCalls := bodyCalls calls sites
  let scope := h.collections codes shapes localCalls
  let body ← h.body path source firstLine scope sites
  let groupFormals := sig.entry.flatMap fun field => match field with
    | .group marker => framePlaces marker
    | _ => []
  Frame.lower path file h.declaration ⟨body,h.exits⟩ shapes localCalls groupFormals h.headers.defaults.forBody tables scope.codes

end Logical

/-- The declaring module supplies the empty value through an ordinary checked constructor. -/
def elaborateDeclaration (calls : Callables) (shapes : RecordShapes) (d : Source.Declaration) :
    Except String (Array Source.Declaration) := do
  let some (raw,fields) := d.emptyValue? | Interface.elaborate calls d
  let (_,_, kind :: ty :: tail) := Source.recordModifiers d.words | d.header.problem "expected a nominal declaration"
  let file := d.header.file
  let path := file.getD "<source>"
  let constructor ←
    if kind == "variant" then do
      let arms := Core.Syntax.Variants.declaredArms (Source.recordMembers tail).fields
      let some (tag :: _) := arms.head? | d.header.problem "derive zero needs a variant case"
      pure (Source.Targets.name raw ++ "." ++ tag)
    else pure "."
  let defaults := String.join (fields.map fun (k,n) => s!", {k}: {n}")
  let text := s!"pub fn {raw}() -> result:{raw} => {constructor}(..0{defaults})"
  let tokens ← lex path text d.header.number
  let h ← Logical.parseTokens path file tokens {} {} ""
  let worker := (calls.nominals.declaration h.declaration).renameProcedure (calls.zeroFactory ty)
  let h := {h with declaration := {worker with emptyValue? := some (ty,fields)}}
  let helper ← Logical.lower path file h "" d.header.number shapes calls
  return #[d] ++ helper

end Vive.Surface.Frame
