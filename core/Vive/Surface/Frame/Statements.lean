-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallRole
import Vive.Surface.Frame.Closure
import Vive.Surface.Frame.Expressions
import Vive.Surface.Frame.Open
import Vive.Surface.Frame.Operations
import Vive.Surface.Frame.Statements.Bindings
import Vive.Surface.Frame.Statements.Match

/-! Elaborate procedure bodies. A lexical block joins structured control,
    typed place bindings, calls, match arms and refusal handlers. -/
namespace Vive.Surface.Frame

open Expressions (mark jump)
open Statements

private def continuation : Compile (List String) := do
  if ← accept "?" then return ["?"]
  if ← accept "or" then
    let site ← peek
    expect "retry"
    let some target := (← get).retryLabel | problem site "retry target outside a retry block"
    return ["else",← recoveryTarget target]
  if ← accept "else" then return ["else",(← name).text]
  if ← accept "->" then
    let mut labels := #[(← name).text]
    while ← accept "," do labels := labels.push (← name).text
    return "->" :: labels.toList
  return []

/-- Both cleanup spellings take places in order. A declared procedure named
    clear or drop has already resolved to a call before this expansion. -/
private def cleanupPlaces (site : Site) (op : String) (places : List String) : Compile Unit := do
  expect ";"
  for place in places do emit site [op,place]

private def operation : Compile Unit := do
  let (site,words) ← operationHead callOperands
  let codes := (← get).codes
  let words := if words.head? == some "tabulate" then words.map codes.extent else words
  if let op :: places := words then
    if ["drop","clear"].contains op && places.length > 1 && (← get).logical.isSome then
      return ← cleanupPlaces site op places
  if ← accept "either" then
    expect ";"
    let next ← freshLabel
    emitBranch site words next next
    mark site next
  else
    let suffix ← continuation
    expect ";"
    match words.head?, suffix with
    | some "parallel", ["?"] =>
      let yes ← freshLabel
      let no ← freshLabel
      emitBranch site words yes no
      mark site no
      emitFailure site
      mark site yes
    | some "parallel", ["else",no] =>
      let yes ← freshLabel
      emitBranch site words yes no
      mark site yes
    | some "parallel", ["->",yes,no] => emitBranch site words yes no
    | _, _ => emit site (words ++ suffix)

private def installRecovery (label : String) : Compile Unit :=
  modify fun s => {s with recoveryLabel := some ⟨label,s.mark⟩}

/-- Compile the body before installing its handler. Both a propagated
    refusal and normal completion of cleanup reach the enclosing handler. -/
private def recoveryHandler (site : Site) (body : Compile Unit) : Compile Unit := do
  let handler ← freshLabel
  let after ← freshLabel
  jump site after
  mark site handler
  -- A handler can jump forward and be entered again on refusal.
  let past := (← get).pastLabel
  modify fun s => {s with pastLabel := true}
  body
  if ← fallsThrough then emitFailure site
  modify fun s => {s with pastLabel := past}
  mark site after
  installRecovery handler

private def hasOneResult (c : Callable) :=
  if let some m := c.frame.logical then m.success.length == 1 else c.successResults.length == 1

private def builtinValue (shapes : RecordShapes) (calls : Callables) (target : String) :=
  extremum target || wordConstructor target || (constructorType? shapes calls target none).isSome ||
  (Id.run (shapes.numericConstructor? (pure ∘ calls.contains) target)).isSome ||
  (shapes.bitConstructor? calls target).isSome

/-- Classify a statement by the resolved signature. A complete physical
    call keeps all of its operands. A final expression can fill one
    anonymous result through the same evaluation as a written return. -/
@[specialize] def callRole? [Monad m] (cursor : Cursor) (shapes : RecordShapes) (calls : Callables)
    (last? : Option Nat) (lookup : String → m (Option Callable)) (receiver : Token → m (Option Callable)) :
    m (Option CallRole) := do
  let ts := cursor.tokens
  let head := ts[cursor.pos]!
  let mut target := head.text
  let mut i := cursor.pos+1
  while i+1 < ts.size && ts[i]!.text == "." do
    target := target ++ "." ++ ts[i+1]!.text
    i := i+2
  unless i+1 < ts.size && ["(","<"].contains ts[i]!.text do return none
  let terminal := last?.any (Logical.Terminal.valueRow ts cursor.pos)
  if let some c ← lookup target then return some (argumentRole cursor c (terminal && hasOneResult c))
  if i > cursor.pos+1 && Logical.Calls.writtenArguments ts[i]! ts[i+1]! then
    if let some c ← receiver {head with text := target} then
      return some (if terminal && hasOneResult c then .result else .expression)
  if terminal && builtinValue shapes calls target then return some .result
  return none

private def procedureStatement? (head : Token) : Compile Bool := do
  let s ← get
  let last? := if s.logical.any (·.success == [anonymousResult]) then Logical.Terminal.outerStop? s.cursor.tokens else none
  let direct := fun name => do
    let target ← callTarget name
    if ← hasCall target then return some (s.calls.get! target)
    return none
  let member := fun t => do return (← receiverCall? t #[]).map (·.callee)
  let some role ← callRole? s.cursor s.shapes s.calls last? direct member | return false
  if role matches .result then
    let some exits := s.logical | return false
    logicalExit (head.toSite.token "return") exits
  else if ← role.physical then operation
  else
    invokeExpression (← syntaxP valueExpression)
    expect ";"
  return true

/-- Resolve implicit scalar modes after imported aliases and local formals
    are available, for both top-level functions and closure bodies. -/
private def scalarModes (s : State) (l : LogicalExits) : LogicalExits :=
  let scalar := fun n =>
    let ty := s.types.getD n ""
    ["word","bool"].contains ty || s.shapes.fixedInteger ty
  {l with readOnly := l.readOnly.filter scalar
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

private def compileBody (contents : Compile Unit) (resume? : Option String := none) : Compile Closure.Forward := do
  let s ← get
  let logical := s.logical.map (scalarModes s)
  modify fun st => {st with logical}
  let start := (← peek).toSite
  if logical.any (fun l => !l.clearFailure.isEmpty) then
    let label ← freshLabel
    modify fun s => {s with failureLabel := label}
  if let some l := logical then
    checkResultDefaults s l
    l.openings.forM namePlace
  contents; expect "<eof>"
  let returned := resume?.isSome && (← get).lines.any (fun line => line.words == ["return","ok"] || line.words.head? == some "tail")
  let continues ← fallsThrough
  if let some l := logical then
    if continues then
      closeExit start l
      if returned then
        emit start ["set",resume?.get!,"1"]
        emit start ["return","err"]
      else emit start ["return","ok"]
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
  return ⟨returned,returned && continues⟩

private inductive StoreForm where
  | field | indexed | other
  deriving BEq

/-- A dotted path may name a field, a collection or a byte selector.
    Other dotted names remain available to calls and primitive operations. -/
private def dottedStore : Compile StoreForm := do
  let mut i := 1
  while (← peekAt i).text == "." do
    let field ← peekAt (i+1)
    i := i+2
    if (← peekAt i).text == "(" && (PackedLayout.parse? field.text true).isSome then
      return .indexed
  match (← peekAt i).text with
  | "=" => return .field
  | "[" => return .indexed
  | op => return if Logical.Layout.Line.updates.contains op && (← peekAt (i+1)).text == "=" then .field else .other

mutual
  private partial def statement : Compile Unit := do
    refreshSelections
    let t ← peek
    let next := (← peekAt 1).text
    let logical := (← get).logical
    let form ← if next == "." then dottedStore else pure .other
    if next == ":" then
      let n ← name; expect ":"
      let s ← get
      let aliases := s.projections.toList ++ s.bindings.toList.filter (fun (source,place) => source != place && !source.startsWith "#")
      let labels := (n.text,aliases) :: s.labelPlaces
      set {s with pastLabel := true, labelPlaces := labels}
      mark n.toSite n.text
    else if logical.isSome && ["drop","clear"].contains t.text && next != "(" && next != "=" then
      discard take
      let mut places := #[]
      repeat
        places := places.push (← resolve (← name).text)
        if !(← accept ",") then break
      cleanupPlaces t.toSite t.text places.toList
    else if logical.isSome && ["read","write"].contains t.text &&
        placeName next && (← peekAt 2).text == "[" then fieldSequence
    else if logical.isSome && (← syntaxP (roleAssignment next)) then tupleAssign
    else if logical.isSome && t.text == "place" && (next == ".." || placeName next) then nameFields
    else if logical.isSome && (← get).cursor.fieldNames[t.text]?.any (·.projected) &&
        (next == "=" || Logical.Layout.Line.updates.contains next && (← peekAt 2).text == "=") then store true
    else if next == ":=" || next == "=" then assignLocals (← name)
    else if logical.isSome && (← assignOpened?) then pure ()
    else if logical.isSome && form == .field then store true
    else if t.text == "permit" && next == "[" && !(← get).cursor.hasPlace t.text then operation
    else if form == .indexed || next == "[" &&
        (logical.isNone || !Logical.Terminal.exitHead t.text || (← get).cursor.hasPlace t.text) then
      store false
    else if logical.isSome && Logical.Terminal.exitHead t.text then
      let call ← if t.text == Logical.Terminal.contextual then hasCall (← callTarget next) else pure false
      logicalExit (← syntaxP (Logical.Terminal.readExit call)) logical.get!
    else if t.text == "return" && next != "(" then
      discard take; returns t.toSite
    else if t.text == "goto" && next != "(" then
      discard take; let n ← name; expect ";"; jump t.toSite n.text
    else if t.text == "guard" then guardEdges
    else if logical.isSome && t.text == "static" && next == "bytes" then
      discard take; discard take
      let symbol ← name
      let binding ← if ← accept "as" then name else pure symbol
      unless Identifier.valid symbol.text && placeName binding.text do
        problem t "a static byte binding requires a local name and a data symbol"
      expect ";"
      discard <| declare binding "bytes" (some symbol.text)
    else if logical.isSome && t.text == "edit" && placeName next then
      Closure.read (fun slot => compileBody contents slot)
    else if t.text == "let" && next != "(" then
      if logical.isSome && (← Closure.starts) then Closure.read (fun slot => compileBody contents slot)
      else localPlaces
    else if logical.isSome && t.text == "using" && next != "(" then
      discard take
      let failureOnly := (← peek).text == "on" && (← peekAt 1).text == "fail"
      if failureOnly then discard take; discard take
      let place ← scopedPlace
      let action := ["drop",← resolve place.text]
      if failureOnly then recoveryHandler t.toSite (emit place.toSite action)
      else closeOnExit place.toSite action
    else if logical.isSome && t.text == "on" && next == "fail" then
      discard take; discard take
      if ← accept "goto" then
        let label ← name
        expect ";"
        installRecovery label.text
      else recoveryHandler t.toSite (scopedBody statement)
    else if logical.isSome && t.text == "match" && next != "(" then
      readMatch t (contents true) block
    else if logical.isSome && t.text == "case" && next != "(" then
      readCase t block
    else if logical.isSome && t.text == "retry" then
      discard take
      let again ← freshLabel
      let outer := (← get).retryLabel
      mark t.toSite again
      modify fun s => {s with retryLabel := some ⟨again,s.mark⟩}
      block
      modify fun s => {s with retryLabel := outer}
    else if logical.isSome && t.text == "with" then
      discard take
      if ← accept "ambient" then
        let outer := (← get).ambientArithmetic
        modify fun s => {s with ambientArithmetic := true}
        block
        modify fun s => {s with ambientArithmetic := outer}
        return
      openPlace contents
    else if logical.isSome && ["(","<","."].contains next && (← procedureStatement? t) then pure ()
    else if t.text == "{" then block
    else if !(← structured? block itemBody) then
      if let some l := logical then
        let hyphenated := next == "-" && (← peekAt 1).column == t.endColumn
        if !hyphenated && (next == ";" || Logical.Layout.Line.updates.contains next || (comparison? next).isSome) then
          logicalExit (t.toSite.token "return") l
        else operation
      else operation

  private partial def contents (armList := false) : Compile Unit := do
    expect "{"
    while !(← accept "}") do
      let t ← peek
      if t.text == "<eof>" then problem t "expected }"
      if armList then
        if t.text == "{" then
          scopedBody (contents true)
          continue
        if t.text != "case" || (← peekAt 1).text == "(" then
          let stack := (← get).matchStack
          modify fun s => {s with matchStack := {stack.head! with outsideArm := some t} :: stack.tail}
      statement

  private partial def itemBody (fields : List PlaceBinding) : Compile Unit := scopedBody do
    fields.forM namePlace
    filteredBody contents

  private partial def block : Compile Unit := scopedBody contents
end

/-- Lexical elaboration names each operand and continuation before Core
    resolves storage, selects workers or assigns instruction positions. -/
def elaborate (path : String) (file : Option String) (declaration : Source.Declaration)
    (tokens : Array Token) (logical : Option LogicalExits := none) (shapes : RecordShapes := {}) (calls : Callables := {})
    (groupFormals : List Source.Formal := []) (placeTypes : PlaceTypes := {}) (tables : Tables := {}) (observe := false)
    (codes : Codes := {}) (members : CodeSymbols := .none) : Except String State := do
  let proc := declaration.procedure.get!
  let calls := calls.enter proc.name
  let signature := proc.frame
  let formals := signature.formals ++ groupFormals
  let scope := Std.HashSet.ofList (formals.map (·.name))
  let types := Std.HashMap.ofList (formals.filterMap fun f => f.type.map fun ty => (f.name,ty))
  let reserved := tokens.foldl (fun occupied t => occupied.insert (symbolText t)) scope
  let values := members.valueNames? shapes calls logical
  let values? := if shapes.usesSelectors reserved then shapes.withSelections calls values types {} else values
  let (_,s) ← Pass.finish (compileBody contents) {
    cursor := {
      path,tokens,placeNames := scope,logicalFrame := logical.isSome
      values?
      scalarEndpoint? := shapes.scalarEndpoint? calls
    }
    procedure := proc.name
    ambientArithmetic := logical.any (·.arithmetic.ambient)
    missingTypes := members.queries
    signature,file,types,scope,reserved,logical,shapes,calls,tables,codes,placeTypes
    observed := if observe then some {} else none}
  s.checkMembers
  return s

/-- All operation semantics, slot lifetimes and entry/exit obligations are
    checked by ordinary Core admission after this structured body is lowered. -/
def lower (path : String) (file : Option String) (declaration : Source.Declaration)
    (tokens : Array Token) (logical : Option LogicalExits := none) (shapes : RecordShapes := {}) (calls : Callables := {})
    (groupFormals : List Source.Formal := []) (placeTypes : PlaceTypes := {}) (tables : Tables := {}) (codes : Codes := {})
    (members : CodeSymbols := .none) : Except String (Array Source.Declaration) := do
  let s ← elaborate path file declaration tokens logical shapes calls groupFormals placeTypes tables (codes := codes) (members := members)
  return #[s.procedureBody declaration] ++ s.helpers

namespace Logical

/-- Field enumeration uses the same lexical type selection as a constructor. -/
def Header.collections (h : Header) (codes : Codes) (shapes : RecordShapes) (types : TypeNames) : Family.Scope :=
  let names := types.shadow h.declaration.procedure.get!.name
  {codes, fields? := fun name => shapes.product? (names.getD name name)}

def lower (path : String) (file : Option String) (h : Header) (source : String)
    (firstLine : Nat) (shapes : RecordShapes) (calls : Callables)
    (framePlaces : Std.HashMap String (List Source.Formal) := {}) (defaults : PlaceTypes := {})
    (arithmetic : ArithmeticMode := .checked) (tables : Tables := {}) (qualifier := "") (codes : Codes := {})
    (sites : Array RowOrigin := #[]) : Except String (Array Source.Declaration) := do
  let procedure := h.declaration.procedure.get!
  let sig := procedure.frame
  let logical ← h.exits arithmetic qualifier
  let codes := CodeScope.forHeader codes calls.nominals h
  let body ← h.body path source firstLine (h.collections codes shapes calls.nominals) sites
  let groupFormals := sig.entry.flatMap fun field => match field with
    | .group marker => framePlaces.getD ((marker.drop 1).splitOn ".").head! []
    | _ => []
  Frame.lower path file h.declaration body.tokens (some logical) shapes calls groupFormals defaults tables codes body.members

end Logical

def Declaration.lower (d : Declaration) (path : String) (file : Option String) : Except String Source.Declaration := do
  return (← Frame.lower path file {header := d.header, procedure := some d.procedure} d.body)[0]!

/-- The declaring module supplies the empty value through an ordinary checked constructor. -/
def elaborateDeclaration (calls : Callables) (shapes : RecordShapes) (d : Source.Declaration) :
    Except String (Array Source.Declaration) := do
  let some (_,fields) := d.emptyValue? | Interface.elaborate calls d
  let (_,_, kind :: ty :: tail) := Source.recordModifiers d.words | d.header.problem "expected a nominal declaration"
  let file := d.header.file
  let path := file.getD "<source>"
  let (initializer,body) ← match kind with
    | "record" =>
      let defaults := String.join (fields.map fun (k,n) => ", " ++ k ++ ": " ++ toString n)
      pure (" = .(..0" ++ defaults ++ ")","")
    | "variant" =>
      let arms := Core.Syntax.Variants.declaredArms (Source.recordMembers tail).fields
      let some (tag :: payload) := arms.head?
        | d.header.problem "derive zero needs a variant case"
      let params ← if payload.isEmpty then pure [] else shapes.fields ty (some tag)
      let args := params.zipIdx.map fun ((_,t),i) => (s!"item{i}",t)
      let values := args.map fun (n,t) => s!"  using on fail {n}:{t} = ..0"
      let inject := String.intercalate " " (["  inject result",tag] ++ args.map Prod.fst)
      pure ("",String.intercalate "\n" (values ++ [inject]))
    | _ => d.header.problem "expected a private product or variant"
  let name := Callables.zeroFactory ty
  let text := "fn " ++ name ++ "() -> result:" ++ ty ++ initializer
  let tokens ← lexFrame path text d.header.number
  let h ← Logical.parseTokens path file tokens {} {} ""
  let h := {h with declaration := {h.declaration with emptyValue? := some (ty,fields)}}
  let helper ← Logical.lower path file h body (d.header.number + 1) shapes calls
  return #[d] ++ helper

end Vive.Surface.Frame
