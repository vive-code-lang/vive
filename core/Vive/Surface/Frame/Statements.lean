-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.FrameInterface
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
    let some target := (← get).retry | problem site "retry target outside a retry block"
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
  syntaxP takeKeyword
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
  modify fun s => {s.setRows saved with
    pastLabel := past, handlers := s.handlers.push s.bodyRows}
  installRecovery handler

private def bindStaticBytes (t : Token) : Compile Unit := do
  syntaxP (takeKeyword *> takeKeyword)
  let symbol ← name
  let binding ← if ← accept "as" then name else pure symbol
  let data := symbol.operandName.unquoted.text
  unless Identifier.valid data do problem t "static bytes requires a data symbol"
  expect ";"
  discard <| declare binding "bytes" (some data)

private def usingPlace (t : Token) (closure : Compile Token) (resume : Compile Unit := pure ()) : Compile Unit := do
  syntaxP takeKeyword
  let failureOnly := (← peek).text == "on" && (← peekAt 1).text == "fail"
  if failureOnly then syntaxP (takeKeyword *> takeKeyword)
  let place ← if Closure.stored (← get).cursor then closure else scopedPlace
  resume
  let action := ["drop",← resolveOperand place]
  if failureOnly then recoveryHandler t.toSite (emit place.toSite action)
  else closeOnExit place.toSite action

private def readHandler (t : Token) (statement : Compile Unit) : Compile Unit := do
  syntaxP (takeKeyword *> takeKeyword)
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
  syntaxP takeKeyword
  let again ← freshLabel
  let outer := (← get).retry
  mark t.toSite again
  modify fun s => {s with retry := some ⟨again,s.mark⟩}
  block
  modify fun s => {s with retry := outer}

private def withBlock (contents block : Compile Unit) : Compile Unit := do
  syntaxP takeKeyword
  if ← accept "ambient" then
    let outer := (← get).logical.arithmetic.ambient
    modify fun s => {s with logical.arithmetic.ambient := true}
    block
    modify fun s => {s with logical.arithmetic.ambient := outer}
    return
  openPlace contents

/-- Borrowed inputs have separate permissions for descriptor and contents.
    Other unmarked inputs preserve the caller's slot. -/
private def inputModes (s : State) (l : LogicalExits) : LogicalExits :=
  let scalar := fun n => s.isScalar (s.types.getD n "")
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
  contents
  syntaxP (Surface.expect "<eof>")
  if ← fallsThrough then
    closeExit start l
    emit start ["return","ok"]
  for handler in (← get).handlers do modify (·.appendHandler handler)
  for (chain,target) in (← get).cleanupBodies do
    for (label,step) in chain do
      mark step.site label
      emitClose step.site step
    emit start (if target.isEmpty then ["return","err"] else ["jump",target])
  let st ← get
  if !l.clearFailure.isEmpty && st.lines.any (fun line => line.words.getLast? == some st.failureLabel) then
    mark start st.failureLabel
    for n in l.clearFailure do emit start ["clear",n]
    emit start ["return","err"]
  for (site,label,closing) in (← get).faults do
    mark site label
    modify fun s => {s with closing}
    emit site ["fault"]
  modify fun s => {s with closing := st.closing}

mutual
  private partial def statement : Compile Unit := do
    refreshSelections
    let t ← peek
    if t.text == "<indent>" then return ← block
    let nextToken ← peekAt 1
    let next := nextToken.text
    let cursor := (← get).cursor
    let binding := localHead cursor next
    let closure := Closure.read (compileBody contents)
    let projected := Logical.Updates.writesPlace cursor t next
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
      syntaxP takeKeyword
      yieldValue t
    else if Logical.Layout.Line.exitWord t.text then
      syntaxP takeKeyword
      logicalExit t
    else if t.text == "goto" && next != "(" then
      syntaxP takeKeyword
      let n ← readLabel
      expect ";"
      jump t.toSite n.text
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
      if t.text == "<splice>" then
        discard take
        let calls := (← get).calls.atSelector t.line
        modify fun s => {s with calls,cursor := {s.cursor with placeVisible := calls.placeVisible}}
      else statement

  private partial def itemBody (fields : List PlaceBinding) : Compile Unit := scopedBody do
    fields.forM namePlace
    filteredBody contents

  private partial def block : Compile Unit := scopedBody contents
end

private def initial (path : String) (file : Option String) (declaration : Source.Declaration)
    (body : Body) (env : Source.FrameInterface) (groupFormals : List Source.Formal)
    (placeTypes : PlaceTypes) (observe : Bool) : State :=
  let ⟨tokens,logical⟩ := body
  let proc := declaration.procedure.get!
  let (calls,shapes) := env.calls.enter proc.name env.shapes
  let signature := proc.frame
  let calls := calls.bindFrames signature.entry
  let formals := signature.formals ++ groupFormals
  let scope := Std.HashSet.ofList (formals.map (·.name))
  let origin := file.getD ""
  let importedPlaces : ImportedPlaces :=
    signature.entry.foldl (init := {}) fun names field => match field with
    | .group marker => match calls.frame? marker with
      | some (frame,_) => if frame.origin == origin then names else
        frame.exposed.foldl (fun m n => m.insert n (frame,n)) names
      | none => names
    | _ => names
  let types := signature.withTypes fun typeOf =>
    Std.HashMap.ofList (formals.filterMap fun f => (typeOf f).map fun ty => (f.name,ty))
  let shapes := if calls.aliasScope.isNone then shapes else
    types.fold (fun acc _ ty => acc.withSlotType ty) shapes
  let reserved := tokens.foldl (fun names t =>
    let word := symbolText t
    if Lexer.letter (Lexer.byteAt word 0) || word == "[" then names.insert word else names)
    (scope.insertMany signature.inputRoots)
  let typeName? := calls.typeName? (Dimension.declared env.codes)
  let values := calls.valueNames? shapes logical.qualifier
  let values? := if shapes.usesSelectors reserved then
      shapes.selectionNames values (fun e => shapes.placeEvidence (shapes.placeType? types) e)
    else values
  {
    cursor := {
      path,tokens,placeNames := scope,placeVisible := calls.placeVisible
      values?
      encoding? := shapes.encoding? calls
      typeName?
      scalarEndpoint? := shapes.scalarEndpoint? calls
    }
    procedure := proc.name
    signature,file,types,scope,reserved,logical,shapes,calls,placeTypes,importedPlaces
    tables := env.tables,codes := env.codes
    observed := if observe then some {} else none}

/-- Lexical elaboration names each operand and continuation before Core
    resolves storage, selects workers or assigns instruction positions. -/
def elaborate (path : String) (file : Option String) (declaration : Source.Declaration)
    (body : Body) (env : Source.FrameInterface) (groupFormals : List Source.Formal)
    (placeTypes : PlaceTypes) (observe := false) : Except String State := do
  let st := initial path file declaration body env groupFormals placeTypes observe
  return (← Pass.finish (compileBody contents) st.physicalBindings).2

/-- All operation semantics, slot lifetimes and entry/exit obligations are
    checked by ordinary Core admission after this structured body is lowered. -/
def lower (path : String) (file : Option String) (declaration : Source.Declaration)
    (body : Body) (env : Source.FrameInterface) (placeTypes : PlaceTypes) : Except String (Array Source.Declaration) := do
  let groupFormals := declaration.procedure.get!.frame.entry.flatMap fun field => match field with
    | .group marker => env.calls.framePlaces (file.getD "") marker
    | _ => []
  let s ← elaborate path file declaration body env groupFormals placeTypes
  return #[s.procedureBody declaration] ++ s.helpers

namespace Logical

/-- Bind static fields and code selections at the procedure's lexical sites. -/
def Header.collections (h : Header) (env : Source.FrameInterface) : Family.Scope :=
  let calls := env.calls
  let parameter? := fun site n =>
    if (h.binders.lookup n).any (fun decl => sameScope calls.bodySites decl site) then some n else none
  {wrapping := (h.declaration.wordArithmetic.getD h.arithmetic).word == .wrapping,
   workerRoles := Closure.inheritedRoles h calls env.shapes env.codes, aliases := calls.aliasScope,
   codes := env.codes, record? := env.shapes.lookup?, typeAt? := StaticWord.resolve calls.nominals env.codes.definition? calls.contains parameter?}

/-- Type a private expression with the same lexical inputs, member
    selections and operand rules as its eventual body. -/
def Header.inferExpression (h : Header) (path : String) (env : Source.FrameInterface) : Except String String := do
  let body ← h.expressionBody path (h.collections env)
  let st := initial path h.declaration.header.file h.declaration ⟨body,h.exits⟩
    env [] h.headers.defaults.forBody false
  Statements.expressionType st

def lower (path : String) (file : Option String) (h : Header) (source : String)
    (firstLine : Nat) (env : Source.FrameInterface) (sites : Array RowOrigin := #[]) : Except String (Array Source.Declaration) := do
  let tokens ← h.body path source firstLine (h.collections env) sites
  Frame.lower path file h.declaration ⟨tokens,h.exits⟩ env h.headers.defaults.forBody

end Logical

/-- The declaring module supplies the empty value through an ordinary checked constructor. -/
def elaborateDeclaration (calls : Callables) (shapes : RecordShapes) (d : Source.Declaration) :
    Except String (Array Source.Declaration) := do
  let some (raw,fields) := d.emptyValue? | Interface.elaborate calls d
  let (_,_, kind :: ty :: tail) := Source.recordModifiers d.words | d.header.problem "expected a nominal declaration"
  let file := d.header.file
  let path := file.getD "<source>"
  let name := spellTarget raw
  let constructor ←
    if kind == "variant" then do
      let arms := Core.Syntax.Variants.declaredArms (Source.recordMembers tail).fields
      let some (tag :: _) := arms.head? | d.header.problem "derive zero needs a variant case"
      pure (Source.Targets.name name ++ "." ++ spellName tag)
    else pure "."
  let defaults := String.join (fields.map fun (k,n) => s!", {spellName k}: {n}")
  let text := s!"pub fn {name}() -> result:{name} => {constructor}(..0{defaults})"
  let tokens ← lex path text d.header.number
  let h ← Logical.parseTokens path file tokens {} {} ""
  let worker := (calls.nominals.declaration h.declaration).renameProcedure (calls.zeroFactory ty)
  let h := {h with declaration := {worker with emptyValue? := some (ty,fields)}}
  let helper ← Logical.lower path file h "" d.header.number (Source.FrameInterface.forBody {shapes,calls} #[])
  return #[d] ++ helper

end Vive.Surface.Frame
