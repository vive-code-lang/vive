-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions
import Vive.Surface.Frame.LiteralWindow
import Vive.Surface.Frame.Open
import Vive.Surface.Frame.Closure
import Vive.Surface.Frame.Logical.Calls
import Vive.Surface.Frame.TupleColumns

namespace Vive.Surface.Frame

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
    emit site [next ++ ":"]
  else
    let suffix ← continuation
    expect ";"
    match words.head?, suffix with
    | some "parallel", ["?"] =>
      let yes ← freshLabel
      let no ← freshLabel
      emitBranch site words yes no
      emit site [no ++ ":"]
      emitFailure site
      emit site [yes ++ ":"]
    | some "parallel", ["else",no] =>
      let yes ← freshLabel
      emitBranch site words yes no
      emit site [yes ++ ":"]
    | some "parallel", ["->",yes,no] => emitBranch site words yes no
    | _, _ => emit site (words ++ suffix)

private def declareAlias (seen : PlaceIndices) (b : PlaceBinding) : Compile PlaceIndices := do
  let s ← get
  let (indices,seen) ← b.capture seen s.path savePlaceIndex
  bindPlaceNames b indices
  return seen

private def namePlace (b : PlaceBinding) : Compile Unit := do discard <| declareAlias {} b

private def nameFields : Compile Unit := do
  expect "place"
  let mut seen : PlaceIndices := {}
  repeat
    seen ← declareAlias seen (← syntaxP (Logical.placeBinding valueExpression))
    if !(← accept ",") then break
  expect ";"

private def localType : Compile (Option String) := do
  unless ← accept ":" do return none
  let raw ← wordsUntil [",",";","="]
  return some ((← get).calls.nominals.annotation raw)

/-- The initializer sees the enclosing bindings and can fill the vacant slot. -/
private def initialValue (n : Token) (ty : String) (e : Expr) : Compile Unit := do
  let dst ← localStorage n ((← get).initialType ty e)
  expressionTo dst e
  nameLocal n dst false

private def initializedPlace (n : Token) (ty : Option String) : Compile Unit := do
  if (← peek).text == "[" then
    let s ← get
    let some ty := (ty <|> s.placeTypes.lookup n.text).filter (s.calls.storageType? · == some (.slice .bytes))
      | problem n "a byte descriptor table needs a bytes[] declaration"
    let rows ← (← syntaxP listLiteral).mapM byteTableRow
    let home ← freshWord
    emit n.toSite ["set",home,toString rows.length]
    let dst ← localStorage n ty
    emit n.toSite (["slice.table",dst,home] ++ rows)
    nameLocal n dst false
    return
  let e ← prepareSelection (← syntaxP valueExpression)
  let s ← get
  if ty.isNone && !s.placeTypes.named.contains n.text && s.logical.isSome then
    if ← bindCall? #[n] e true then return
  let annotation := ty <|> s.placeTypes.lookup n.text
  let ty ← if annotation.isNone && s.logical.isSome then bindingType e else pure (annotation.getD "")
  initialValue n ty e

private def localPlaces : Compile Unit := do
  expect "let"
  if (← get).logical.isSome && (← accept "..") then
    let target ← name
    expect ";"
    let some ty ← nameType target.text | problem target "expected a typed record place"
    for (field,ft) in ← liftM ((← get).shapes.fields ty) do
      discard <| declare (target.toSite.token field) ft
    return
  repeat
    let mut names := #[← name]
    discard <| accept "?"
    if (← get).logical.isSome then
      while ![":",",",";","="].contains (← peek).text do names := names.push (← name)
    let ty ← localType
    if names.size == 1 && (← accept "=") then initializedPlace names[0]! ty
    else
      let context := (← get).placeTypes
      for n in names do discard <| declare n ((ty <|> context.lookup n.text).getD "")
    if !(← accept ",") then break
  expect ";"

/-- A returned scalar is copied; a move explicitly consumes its origin. Stage
    each RHS before publishing to the frame, including retained places. -/
private def returns (site : Site) : Compile Unit := do
  let arm ← take
  unless arm.text == "ok" || arm.text == "err" do problem arm "expected return ok or return err"
  let sig := (← get).signature
  let exit_ := if arm.text == "ok" then sig.ok else sig.err
  let explicitNames := exit_.fields.filterMap fun s =>
    if s.startsWith "@" || s.startsWith "%" then none else some ((s.splitOn ":").head!)
  let available := (sig.exitFields exit_).map fun s => (s.splitOn ":").head!
  let mut writes : Array (String × String × Bool) := #[]
  if (← accept "(") && !(← accept ")") then
    repeat
      let t ← peek
      let dst ← if (← peekAt 1).text == "=" then do
        let n ← name
        expect "="
        unless available.contains n.text || available.any (·.startsWith "%") do
          problem n s!"{n.text} is not present on the {arm.text} exit"
        pure n.text
      else match explicitNames[writes.size]? with
        | some n => pure n
        | none => problem t s!"no positional place on the {arm.text} exit"
      if writes.any (·.1 == dst) then problem t s!"duplicate return destination '{dst}'"
      let moving := (← peek).text == "move" && (← peekAt 1).text == "("
      let tmp ← if moving then do
        expect "move"; expect "("
        let src ← resolve (← name).text
        expect ")"
        let ty := ((← placeType src) <|> sig.resultType dst).getD ""
        let tmp ← freshSlot ty
        emit t.toSite ["move",src,tmp]
        pure tmp
      else do
        let tmp ← freshWord
        expressionInto tmp
        pure tmp
      writes := writes.push (dst,tmp,moving)
      if ← accept ")" then break
      expect ","
  expect ";"
  for (dst,tmp,moving) in writes do
    emit site (if moving then ["move",tmp,dst] else ["set",dst,tmp])
  emit site ["return",arm.text]

/-- A word that is still in its original place at publication can be
    read directly. Preserve every earlier operand that a later expression
    can edit and every word an earlier publication can overwrite. -/
private def readyWord? (dst : String) (e : Expr) (later : Bool)
    (published : Std.HashSet String) : Compile (Option String) := do
  if (← placeType dst).any (· != "word") then return none
  match e with
  | .name t =>
    let src ← resolve t.text
    if later || published.contains src || (← get).types[src]? != some "word" then return none
    return some src
  | .literal t n =>
    if n > wordMax then problem (t.token "") "integer does not fit in a word"
    return some (toString n)
  | .unary { text := "..", .. } (.literal _ 0) => return some "0"
  | .boolean _ v => return some (if v then "1" else "0")
  | _ => return none

private def stageValues (destinations : List String) (values : List Expr)
    (save : String → Expr → Bool → Compile String) : Compile (Array String) := do
  let select := destinations.length > 1 && Vive.allDistinct destinations
  let mut edits := values.countP mayEdit
  let mut staged := #[]
  let mut published := {}
  for (dst,e) in destinations.zip values do
    if mayEdit e then edits := edits - 1
    let later := edits != 0
    let held ← if select then readyWord? dst e later published else pure none
    let src ← match held with
      | some value => pure value
      | none => save dst e later
    staged := staged.push src
    if src != dst then published := published.insert dst
  return staged

private def stageReturn (destinations : List String) (values : List Expr) :
    Compile (Array (String × String)) := Observe.group do
  let single := destinations.length == 1
  let sources ← stageValues destinations values fun dst e later => do
    if let .name src := e then
      if (← resolve src.text) == dst then return ← hold e dst later
    let slot := (← get).calls.resultPlace ((← placeType dst).getD "word")
    let place ← if single || slot.direct then pure dst else freshSlot slot.ty
    expressionTo place e
    return place
  return destinations.toArray.zip sources

private def resultOperands (site : Token) (first : Expr) (names : List String) : Compile (Array Expr) := do
  let mut es := #[first]
  while ← accept "," do es := es.push (← syntaxP resultOperand)
  expect ";"
  let some supply := resultRange? es.toList names.length | return es
  return (← expandRange site es.toList names rangeArgument fun _ => supply).toArray

private def logicalExit (t : Token) (exits : LogicalExits) : Compile Unit := do
  let failing := t.text == "fail"
  let destinations := if failing then exits.failure else exits.success
  if !(← accept ";") then
    let first ← syntaxP resultOperand
    let forwarded ← if (← peek).text == ";" && destinations.length != 1 then
      returnCall? destinations first (exits.canComplete (!failing) 1) else pure false
    if forwarded then
      expect ";"
    else
      let args ← resultOperands t first destinations
      let values := exits.complete (!failing) args.toList
      unless destinations.length == values.length do problem t s!"expected {destinations.length} return values"
      for (dst,src) in ← stageReturn destinations values do
        if dst != src then
          emit t.toSite (if (← placeType dst) == some "word" then ["set",dst,src] else ["move",src,dst])
  closeTo 0 failing
  for n in (if failing then exits.clearFailure else exits.clearSuccess) do
    emit t.toSite ["clear",n]
  emit t.toSite ["return",if failing then "err" else "ok"]

private def installRecovery (label : String) : Compile Unit :=
  modify fun s => {s with recoveryLabel := some ⟨label,s.mark⟩}

/-- Compile the body before installing its handler. Both a propagated
    refusal and normal completion of cleanup reach the enclosing handler. -/
private def recoveryHandler (site : Site) (body : Compile Unit) : Compile Unit := do
  let handler ← freshLabel
  let after ← freshLabel
  emit site ["jump",after]
  emit site [handler ++ ":"]
  -- A handler can jump forward and be entered again on refusal.
  let past := (← get).pastLabel
  modify fun s => {s with pastLabel := true}
  body
  if ← fallsThrough then emitFailure site
  modify fun s => {s with pastLabel := past}
  emit site [after ++ ":"]
  installRecovery handler

private def tupleAssign : Compile Unit := do
  let (names,declaration) ← syntaxP tupleHead
  let mut exprs := #[]
  if let some values ← syntaxP (eachOperands? names.size) then
    expect ";"
    exprs := values
  else
    let first ← syntaxP resultOperand
    if (← peek).text == ";" then
      if ← bindCall? names first declaration then
        expect ";"
        return
    exprs ← resultOperands names[0]! first (names.toList.map tupleRole)
  unless exprs.size == names.size do problem names[0]! "tuple assignment arity mismatch"
  if declaration then return ← declareTuple names exprs
  if let #[n] := names then return ← expressionTo (← bindLocal n "word") exprs[0]!
  let destinations ← names.mapM fun n => writablePlace n
  let values ← stageValues destinations.toList exprs.toList fun dst e _ => do
    let tmp ← freshSlot ((← placeType dst).getD "word")
    expressionTo tmp e
    return tmp
  for (n,tmp) in names.toList.zip values.toList do
    let dst ← bindLocal n "word"
    let ty := (← placeType dst).getD "word"
    if ty == "word" then emit n.toSite ["set",dst,tmp]
    else
      emit n.toSite ["dup",dst,tmp]
      emit n.toSite ["clear",tmp]

/-- A chained assignment evaluates its word once. The rightmost place receives
    it first after successful evaluation. The refusal continuation sees no chained writes. -/
private def assignLocals (first : Token) : Compile Unit := do
  let declaration ← accept ":="
  unless declaration do expect "="
  let mut targets := #[first]
  if !declaration && (← get).logical.isSome then
    while placeName (← peek).text && (← peekAt 1).text == "=" do
      targets := targets.push (← name)
      expect "="
  let e ← prepareSelection (← syntaxP valueExpression)
  let logical := (← get).logical.isSome
  if logical && targets.size == 1 then
    if ← bindCall? targets e declaration then
      expect ";"
      return
  if declaration then
    initialValue first (← bindingType e) e
    expect ";"
    return
  let mut destinations := #[]
  for n in targets.reverse do
    let dst ← if logical && !(← get).cursor.hasPlace n.text then bindLocal n (← bindingType e)
      else writablePlace n
    if targets.size > 1 && (← placeType dst) != some "word" then problem n "chained assignment requires word places"
    destinations := destinations.push dst
  if targets.size == 1 then expressionTo destinations[0]! e
  else
    let simple := match e with | .name _ | .literal .. | .boolean .. => true | _ => false
    let value ← if simple then expressionValue e else do
      let staged ← freshWord
      expressionTo staged e
      pure staged
    for (n,dst) in targets.reverse.zip destinations do
      emit n.toSite ["set",dst,value]
  expect ";"

private def assignOpened? : Compile Bool := do
  let some (root,fields) ← syntaxP (Logical.openingBefore? ":=") | return false
  assignLocals root
  fields.forM namePlace
  return true

/-- Literal alternatives in one arm share its body and continuation. -/
private def patterns : Compile (Array Token) := do
  let mut members := #[← take]
  while ← accept "|" do members := members.push (← take)
  expect "=>"
  return members

/-- Resolve names only in the arm labels of this match. The subject and
    arm bodies retain the enclosing scope. -/
private def MatchContext.literal (ctx : MatchContext) (key : Token) : Compile Nat := do
  if Identifier.valid key.text then
    if let some (family,group) := ctx.family then return ← memberValue family group key
    if let some (.literal _ n) ← syntaxP (Surface.openedLiteral? key) then return n
  let value ← syntaxP (Surface.number key)
  if value > wordMax then problem key "integer does not fit in a word"
  return value

/-- A literal match can reject holes in one word before testing individual
    arms. The unsigned span check prevents a wrapped shift from matching
    another group. Dynamic patterns keep their original evaluation order. -/
private def matchGuard (site : Site) (entry : Nat) (ctx : MatchContext) : Compile Unit := do
  let some keys := ctx.literals | return
  let results := ctx.fallback.bind (fun _ => ctx.results)
  let some (base,window) := literalWindow? keys ctx.arms results | return
  let fallback := ctx.fallback.getD ctx.doneLabel
  let offset ← if base == 0 then pure ctx.subject else freshWord
  let file := (← get).file
  let line := fun words => Source.Line.mk site.line words file site.column
  let mut guardLines := #[]
  if base != 0 then guardLines := guardLines.push (line ["sub",offset,ctx.subject,toString base])
  match window with
  | .dense width =>
    guardLines := guardLines.push (line ["lt",offset,toString width,"->",ctx.nextLabel,fallback])
  | .sparse mask =>
    let bit ← freshWord
    guardLines := guardLines ++ #[line ["lt",offset,"64","else",fallback],
      line ["shr",bit,toString mask,offset], line ["and",bit,bit,"1"],
      line ["eq",bit,"0","->",fallback,ctx.nextLabel]]
  modify fun s => {s with matchGuards := s.matchGuards.insert entry guardLines}

/-- A compile-time iteration encloses each expansion in a lexical block.
    Inside a match, every arm already binds its own names. Keep the arms
    in order and check exhaustiveness across the enclosing group. -/
private def armDepth (current : Nat) : Compile Nat := do
  let mut depth := current
  while depth > 0 do
    if ← accept "{" then depth := depth + 1
    else if ← accept "}" then depth := depth - 1
    else break
  return depth

/-- Byte literals of different lengths cannot match the same view. Dispatch
    on its extent once, then test same-length arms in their authored order. -/
private def byteMatch (site : Site) (subject : String) (body : Compile Unit) : Compile Unit := do
  expect "{"
  let choose ← freshLabel
  let done_ ← freshLabel
  emit site ["jump",choose]
  let mut widths := #[]
  let mut arms : Std.HashMap Nat (Array (Token × String)) := {}
  let mut defaultArm := none
  let mut depth := 1
  repeat
    depth ← armDepth depth
    if depth == 0 then break
    expect "case"
    let members ← patterns
    if defaultArm.isSome then problem members[0]! "unreachable case after default"
    let target ← freshLabel
    for pattern in members do
      if pattern.text == "_" then
        unless members.size == 1 do problem pattern "the default must be a separate match arm"
        defaultArm := some target
      else
        let bytes ← liftM <| Core.ByteLiterals.decode pattern.text
        if !arms.contains bytes.size then widths := widths.push bytes.size
        arms := arms.insert bytes.size ((arms.getD bytes.size #[]).push (pattern,target))
    emit members[0]!.toSite [target ++ ":"]
    body
    if ← fallsThrough then emit site ["jump",done_]
  if widths.isEmpty && defaultArm.isNone then problem (site.token "match") "expected a match arm"
  let fallback := defaultArm.getD done_
  emit site [choose ++ ":"]
  let count ← freshWord
  let equal ← freshWord
  emit site ["bytes.len",count,subject]
  let ordered := widths.qsort (· < ·)
  if ordered.size > 1 then
    let delta ← freshWord
    emit site ["sub",delta,count,toString ordered[0]!]
    emit site ["le",delta,toString (ordered.back! - ordered[0]!),"else",fallback]
  for width in ordered do
    let next ← freshLabel
    emit site ["eq",count,toString width,"else",next]
    for (pattern,target) in arms[width]! do
      emit pattern.toSite ["bytes.equal",equal,subject,pattern.text]
      emit pattern.toSite ["eq",equal,"0","else",target]
    emit site ["jump",fallback]
    emit site [next ++ ":"]
  emit site ["jump",fallback]
  emit site [done_ ++ ":"]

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
      closeTo 0
      for n in l.clearSuccess do emit start ["clear",n]
      if returned then
        emit start ["set",resume?.get!,"1"]
        emit start ["return","err"]
      else emit start ["return","ok"]
    for (chain,target) in (← get).cleanupBodies do
      for (label,step) in chain do
        emit step.site [label ++ ":"]
        emit step.site step.words
      emit start (if target.isEmpty then ["return","err"] else ["jump",target])
    let st ← get
    if !l.clearFailure.isEmpty && st.lines.any (fun line => line.words.getLast? == some st.failureLabel) then
      emit start [st.failureLabel ++ ":"]
      for n in l.clearFailure do emit start ["clear",n]
      emit start ["return","err"]
  return ⟨returned,returned && continues⟩

/-- Each arm binds fresh lexical names. One exhaustive Core match checks
    the case set and transfers or lends the selected payload. -/
private def variantMatch (site : Site) (subject ty : String) (shared : Bool)
    (block : Compile Unit) : Compile Unit := do
  let shapes := (← get).shapes
  let done_ ← freshLabel
  let at_ := (← get).lines.size
  emit site ["match",subject]
  expect "{"
  let mut arms := #[]
  let mut depth := 1
  repeat
    depth ← armDepth depth
    if depth == 0 then break
    discard <| accept "case"
    let tag ← name
    let fields ← liftM <| shapes.fields ty (some tag.text)
    let target ← freshLabel
    emit tag.toSite [target ++ ":"]
    let payload ← withScope do
      let mut payload := #[]
      if !fields.isEmpty then
        expect "("
        for ((_,field),i) in fields.zipIdx do
          if i != 0 then expect ","
          let binding ← name
          let field := shapes.caseType ty shared field
          let dst ← if binding.text == "_" then do
              let temp ← freshSlot field
              emit binding.toSite ["drop",temp]
              pure temp
            else declare binding field
          payload := payload.push dst
        expect ")"
      expect "=>"
      block
      if ← fallsThrough then emit site ["jump",done_]
      pure payload
    arms := arms.push (tag.text :: payload.toList ++ ["->",target])
    discard <| accept ","
  let dispatch := ["match",subject] ++ List.intercalate ["|"] arms.toList
  modify fun s => {s with lines := s.lines.modify at_ fun l => {l with content := .text dispatch}}
  emit site [done_ ++ ":"]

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
      emit n.toSite [n.text ++ ":"]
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
    else if next == "[" || form == .indexed then
      store false
    else if logical.isSome && Logical.Terminal.exitHead t.text then
      let call ← if t.text == Logical.Terminal.contextual then hasCall (← callTarget next) else pure false
      logicalExit (← syntaxP (Logical.Terminal.readExit call)) logical.get!
    else if t.text == "return" && next != "(" then
      discard take; returns t.toSite
    else if t.text == "goto" && next != "(" then
      discard take; let n ← name; expect ";"; emit t.toSite ["jump",n.text]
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
      let place ← peek
      let op := (← peekAt 1).text
      if op == ":=" || failureOnly && op == "=" then assignLocals (← name)
      else
        discard name
        if let some ty ← localType then
          expect "="
          initializedPlace place (some ty)
        expect ";"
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
      discard take
      let source ← syntaxP valueExpression
      let ty ← bindingType source
      if ty == "bytes" || ty == "mutbytes" then
        return ← byteMatch t.toSite (← expressionValue source) block
      if let some (record,shared) := (← get).shapes.variant? ty then
        return ← variantMatch t.toSite (← expressionValue source) record shared block
      let family ← if ← accept "as" then do
          let label ← name
          pure (some (label.text, ← findFamily label))
        else pure none
      let subject ← freshWord
      expressionTo subject source
      let done_ ← freshLabel
      let next_ ← freshLabel
      let entry := (← get).lines.size
      let outer := (← get).matchStack
      modify fun s => {s with matchStack := {subject, family, doneLabel := done_, nextLabel := next_} :: outer}
      scopedBody (contents true)
      let ctx := (← get).matchStack.head!
      if ctx.fallback.isNone then
        if let some row := ctx.outsideArm then problem row "expected a match arm"
        if ctx.arms == 0 then problem t "expected a match arm"
        emit t.toSite [ctx.nextLabel ++ ":"]
      matchGuard t.toSite entry {ctx with nextLabel := next_}
      modify fun s => {s with matchStack := outer}
      emit t.toSite [done_ ++ ":"]
    else if logical.isSome && t.text == "case" && next != "(" then
      discard take
      let ctx :: outer := (← get).matchStack | problem t "case must be inside match"
      if ctx.fallback.isSome then problem t "unreachable case after default"
      let skip ← freshLabel
      emit t.toSite [ctx.nextLabel ++ ":"]
      let wild ← accept "_"
      let mut literals := ctx.literals
      if !wild && (← peekAt 1).text == "|" then
        let members ← patterns
        let enter ← freshLabel
        for (key,i) in members.toList.zipIdx do
          let value ← ctx.literal key
          literals := literals.map (·.push value)
          if i+1 == members.size then emit key.toSite ["eq",ctx.subject,toString value,"else",skip]
          else
            let next ← freshLabel
            emit key.toSite ["eq",ctx.subject,toString value,"->",enter,next]
            emit key.toSite [next ++ ":"]
        emit t.toSite [enter ++ ":"]
      else
        unless wild do
          let key ← if ctx.family.isNone then operand else do pure (toString (← ctx.literal (← take)))
          literals := do return (← literals).push (← key.toNat?)
          emit t.toSite ["eq",ctx.subject,key,"else",skip]
        expect "=>"
      let cursor := (← get).cursor
      let updated := {ctx with
        results := ctx.results.bind (fun prev => (literalResults? logical cursor).map (· :: prev))
        nextLabel := skip
        literals
        arms := if wild then ctx.arms else ctx.arms+1
        fallback := if wild then some ctx.nextLabel else none}
      modify fun s => {s with matchStack := updated :: outer}
      block
      if ← fallsThrough then emit t.toSite ["jump",ctx.doneLabel]
    else if logical.isSome && t.text == "retry" then
      discard take
      let again ← freshLabel
      let outer := (← get).retryLabel
      emit t.toSite [again ++ ":"]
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
        if !hyphenated && (next == ";" || ["+","-%","-","+%","*","*%","/","%","&","^","|","<<",">>","<<%",">>%","==","!=","<","<=",">",">="].contains next) then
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
end Vive.Surface.Frame
