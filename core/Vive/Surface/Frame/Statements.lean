-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions

namespace Vive.Surface.Frame

private def continuation : Compile (List String) := do
  if ← accept "?" then return ["?"]
  if ← accept "or" then
    let site ← peek
    expect "retry"
    let some target := (← get).retryLabel | problem site "retry target outside a retry block"
    return ["else",target]
  if ← accept "else" then return ["else",(← name).text]
  if ← accept "->" then
    let mut labels := #[(← name).text]
    while ← accept "," do labels := labels.push (← name).text
    return "->" :: labels.toList
  return []

private def operation : Compile Unit := do
  let (site,words) ← operationHead
  if ← accept "either" then
    expect ";"
    let next ← freshLabel
    emit site (words ++ ["->",next,next])
    emit site [next ++ ":"]
  else
    let suffix ← continuation
    expect ";"
    emit site (words ++ suffix)

private def localPlaces : Compile Unit := do
  expect "let"
  repeat
    let mut names := #[← name]
    discard <| accept "?"
    if (← get).logical.isSome then
      while ![":",",",";","="].contains (← peek).text do names := names.push (← name)
    let ty ← if ← accept ":" then some <$> wordsUntil [",",";","="] else pure none
    let context := (← get).placeTypes
    for n in names do
      let dst ← declare n ((ty <|> context.lookup n.text).getD "")
      if names.size == 1 && (← accept "=") then expressionInto dst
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

/-- Construct or transfer an owning result in a temporary. The final move
    publishes it only after all other return operands have been evaluated. -/
private def ownedResult (dst : String) (e : Expr) : Compile String := do
  let ty := (← placeType dst).getD ""
  let tmp ← freshSlot ty
  match e with
  | .unary op (.name src) =>
    unless op.text == "move" do problem op "expected a moved result"
    emit op.toSite ["move",← resolve src.text,tmp]
  | .unary op (.field (.name src) field) =>
    unless op.text == "move" do problem op "expected a moved field"
    let root ← resolve src.text
    let some record ← placeType root | problem src "unknown record place"
    let fields ← liftM <| (← get).shapes.fields record
    unless fields.map (·.1) == [field.text] do
      problem field "use explicit destructuring for the other fields"
    emit op.toSite ["unpack",root,tmp]
  | .call constructor args =>
    let (record,_) ← liftM <| Core.typeApplication ty
    let shapes := (← get).shapes
    let variant := shapes[record]?.any (fun shape => shape.alternatives.contains constructor.text)
    unless variant || record == constructor.text do
      let value ← expressionValue e
      emit e.site ["move",value,tmp]
      return tmp
    let fields ← liftM <| shapes.fields ty (if variant then some constructor.text else none)
    unless args.size == fields.length do problem constructor "wrong number of record fields"
    let mut operands := #[]
    for ((_,fieldType),arg) in fields.zip args.toList do
      let place ← match arg with
        | .unary op (.name src) => do
          unless op.text == "move" do problem op "expected move"
          resolve src.text
        | _ => do
          unless fieldType == "word" do problem constructor "owning constructor fields require move"
          let scalar ← freshWord
          expressionTo scalar arg
          pure scalar
      operands := operands.push place
    emit constructor.toSite ((if variant then ["inject",tmp,constructor.text] else ["pack",tmp]) ++ operands.toList)
  | _ => problem (e.site.token "") "expected an owning constructor or move"
  return tmp

/-- A literal or a scalar in disjoint storage already holds its value.
    Preserve the usual tuple snapshot for expressions that can refuse or
    read a destination overwritten earlier in the publication. -/
private def independentScalars (destinations : List String) (es : List Expr) :
    Compile (Option (Array String)) := do
  if !Vive.allDistinct destinations then return none
  let mut args := #[]
  let mut written : Std.HashSet String := {}
  for (dst,e) in destinations.zip es do
    if (← get).types[dst]?.any (· != "word") then return none
    let mut value := ""
    match e with
    | .name t =>
      let src ← resolve t.text
      if written.contains src || (← get).types[src]? != some "word" then return none
      value := src
    | .literal t n =>
      if n > wordMax then problem (t.token "") "integer does not fit in a word"
      value := toString n
    | .boolean _ v => value := if v then "1" else "0"
    | _ => return none
    args := args.push value
    if value != dst then written := written.insert dst
  return some args

private def logicalExit (t : Token) (exits : LogicalExits) : Compile Unit := do
  let failing := t.text == "fail"
  let destinations := if failing then exits.failure else exits.success
  if !(← accept ";") then
    let mut values := #[]
    for _ in destinations do
      if !values.isEmpty then expect ","
      values := values.push (← syntaxP Surface.expression)
    expect ";"
    let mut staged := #[]
    let direct ← if destinations.length > 1 then independentScalars destinations values.toList else pure none
    for ((n,e),i) in (destinations.zip values.toList).zipIdx do
      if let some vs := direct then
        staged := staged.push (n,vs[i]!)
        continue
      if let .name src := e then
        if (← resolve src.text) == n then
          staged := staged.push (n,n)
          continue
      let ty := (← placeType n).getD "word"
      if ty != "word" && ty != "bool" && !(← isFloatType ty) then
        let term := match e with | .propagate _ v => v | v => v
        if let .unary op _ := term then
          if op.text == "&" then
            if destinations.length == 1 then
              expressionTo n term
              staged := staged.push (n,n)
            else
              let tmp ← freshSlot ty
              expressionTo tmp term
              staged := staged.push (n,tmp)
            continue
        if let .call callee _ := term then
          if (← lookupCall callee).isSome then
            if destinations.length == 1 then
              expressionTo n e
              staged := staged.push (n,n)
            else staged := staged.push (n,← expressionValue e)
            continue
        staged := staged.push (n,← ownedResult n term)
      else if destinations.length == 1 then
        expressionTo n e
        staged := staged.push (n,n)
      else
        let tmp ← freshSlot ty
        expressionTo tmp e
        staged := staged.push (n,tmp)
    for (dst,src) in staged do
      if dst != src then
        emit t.toSite (if (← placeType dst) == some "word" then ["set",dst,src] else ["move",src,dst])
  for record in (← get).opened do
    if failing || !record.consume then emit t.toSite record.pack
  for n in (if failing then exits.clearFailure else exits.clearSuccess) do
    emit t.toSite ["clear",n]
  emit t.toSite ["return",if failing then "err" else "ok"]

/-- Compile the body before installing its handler. Both a propagated
    refusal and normal completion of cleanup reach the enclosing handler. -/
private def recoveryHandler (site : Site) (body : Compile Unit) : Compile String := do
  if ← accept "goto" then
    let label ← name
    expect ";"
    return label.text
  let handler ← freshLabel
  let after ← freshLabel
  emit site ["jump",after]
  emit site [handler ++ ":"]
  withScope body
  if ← fallsThrough then emitFailure site
  emit site [after ++ ":"]
  return handler

private def tupleAssign : Compile Unit := do
  let mut names := #[← name]
  while ← accept "," do names := names.push (← name)
  expect "="
  let first ← syntaxP Surface.expression
  let mut values := #[]
  let mut destinations := #[]
  for n in names do
    if (← get).logical.any (fun l => l.readOnly.contains n.text) then problem n "assignment requires an edit parameter"
    destinations := destinations.push (← resolve n.text)
  let rhs := match first with | .propagate _ e => e | e => e
  if let .call t args := rhs then
    if (← peek).text == ";" then
      let some c ← lookupCall t | problem t "tuple call requires a declared signature"
      let outs := c.successResults
      unless names.size == outs.length do problem t "call result arity mismatch"
      let mut bound := #[]
      for (n,f) in names.toList.zip outs do
        let dst ← resolve n.text
        bound := bound.push (← if (← get).types.contains dst then pure dst else declare n (f.type.getD "word"))
      let results ← callResults t args c bound.toList
      for ((dst,tmp),f) in (bound.toList.zip results.toList).zip outs do
        if dst == tmp then continue
        if f.type == some "word" then
          emit t.toSite ["set",dst,tmp]; emit t.toSite ["clear",tmp]
        else emit t.toSite ["move",tmp,dst]
      expect ";"
      return
  let mut exprs := #[first]
  while ← accept "," do exprs := exprs.push (← syntaxP Surface.expression)
  expect ";"
  unless exprs.size == names.size do problem names[0]! "tuple assignment arity mismatch"
  if let some direct ← independentScalars destinations.toList exprs.toList then
    values := direct
  else
    for (dst,e) in destinations.zip exprs do
      let tmp ← freshSlot ((← placeType dst).getD "word")
      expressionTo tmp e
      values := values.push tmp
  for (n,tmp) in names.toList.zip values.toList do
    let dst ← resolve n.text
    let dst ← if (← get).types.contains dst then pure dst else declare n "word"
    if ← isFloatType ((← placeType dst).getD "word") then
      emit n.toSite ["dup",dst,tmp]
      emit n.toSite ["clear",tmp]
    else emit n.toSite ["set",dst,tmp]

/-- A chained assignment evaluates its word once. The rightmost place receives
    it first after successful evaluation. The refusal continuation sees no chained writes. -/
private def assignLocals : Compile Unit := do
  let first ← name
  let declaration ← accept ":="
  unless declaration do expect "="
  let mut targets := #[first]
  if !declaration && (← get).logical.isSome then
    while Identifier.valid (← peek).text && (← peekAt 1).text == "=" do
      targets := targets.push (← name)
      expect "="
  let e ← syntaxP Surface.expression
  let mut destinations := #[]
  for n in targets.reverse do
    if (← get).logical.any (fun l => l.readOnly.contains n.text) then problem n "assignment requires an edit parameter"
    if (← get).inferredAt[n.text]? == some n.line then
      if let some ty ← hostType? e then modify fun s => {s with types := s.types.insert n.text ty}
    let inferred := (← get).logical.isSome && (← placeType n.text).isNone
    let dst ← if declaration || inferred then declare n (← bindingType e) else resolve n.text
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

/-- Literal alternatives in one arm share its body and continuation. -/
private def patterns : Compile (Array Token) := do
  let mut members := #[← take]
  while ← accept "|" do members := members.push (← take)
  expect "=>"
  return members

/-- A literal match can reject holes in one word before testing individual
    arms. The unsigned span check prevents a wrapped shift from matching
    another group. Dynamic patterns keep their original evaluation order. -/
private def matchGuard (site : Site) (entry : Nat) (ctx : MatchContext) : Compile Unit := do
  if ctx.arms ≤ 4 then return
  let some keys := ctx.literals | return
  let some fallback := ctx.fallback | return
  let some first := keys[0]? | return
  let lo := keys.foldl min first
  let hi := keys.foldl max first
  if hi - lo ≥ 64 then return
  let base := if hi < 64 then 0 else lo
  -- Alternatives with one body can share a comparison in native code.
  -- Charge the range check, shift, bit test, branch and optional subtraction.
  if base != 0 && ctx.arms ≤ 5 then return
  let mask := keys.foldl (fun bits k => bits ||| (1 <<< (k-base))) 0
  let offset ← if base == 0 then pure ctx.subject else freshWord
  let bit ← freshWord
  let file := (← get).file
  let line := fun words => Source.Line.mk site.line words file site.column
  let mut guardLines := #[]
  if base != 0 then guardLines := guardLines.push (line ["sub",offset,ctx.subject,toString base])
  guardLines := guardLines ++ #[line ["lt",offset,"64","else",fallback],
    line ["shr",bit,toString mask,offset], line ["and",bit,bit,"1"],
    line ["eq",bit,"0","->",fallback,ctx.nextLabel]]
  modify fun s => {s with matchGuards := s.matchGuards.insert entry guardLines}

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
  while !(← accept "}") do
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
  let some fallback := defaultArm | problem (site.token "match") "byte match requires a default case"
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

mutual
  private partial def statement : Compile Unit := do
    let t ← peek
    let next := (← peekAt 1).text
    let logical := (← get).logical
    if next == ":" then
      let n ← name; expect ":"
      emit n.toSite [n.text ++ ":"]
    else if logical.isSome && ["drop","clear"].contains t.text && next != "(" && next != "=" then
      discard take
      repeat
        let n ← name
        emit n.toSite [t.text,← resolve n.text]
        if !(← accept ",") then break
      expect ";"
    else if logical.isSome && ["read","write"].contains t.text &&
        Identifier.valid next && (← peekAt 2).text == "[" then fieldSequence
    else if logical.isSome && next == "," then tupleAssign
    else if next == ":=" || next == "=" then
      assignLocals
    else if logical.isSome && next == "." && (← peekAt 3).text == "=" then
      discard take; discard take
      let field ← name
      expect "="
      let some dst := (← get).projections[t.text ++ "." ++ field.text]? | problem t "field assignment requires an open record"
      expressionInto dst
      expect ";"
    else if next == "[" || (next == "." && ((← peekAt 3).text == "[" ||
        ((← peekAt 3).text == "(" && ["u16","u24","u32","u48","u64"].contains (← peekAt 2).text))) then
      store
    else if logical.isSome && ["fail","return"].contains t.text then
      discard take; logicalExit t logical.get!
    else if t.text == "return" && next != "(" then
      discard take; returns t.toSite
    else if t.text == "goto" && next != "(" then
      discard take; let n ← name; expect ";"; emit t.toSite ["jump",n.text]
    else if t.text == "guard" then guardEdges
    else if t.text == "let" && next != "(" then localPlaces
    else if logical.isSome && t.text == "on" && next == "fail" then
      discard take; discard take
      let handler ← recoveryHandler t.toSite statement
      modify fun s => {s with recoveryLabel := some (handler,s.opened.length)}
    else if logical.isSome && t.text == "match" && next != "(" then
      discard take
      let source ← syntaxP Surface.expression
      if let .name n := source then
        let view ← resolve n.text
        if (← placeType view).any (fun ty => ty == "bytes" || ty == "mutbytes") then
          return ← byteMatch t.toSite view block
      let subject ← freshWord
      expressionTo subject source
      let done_ ← freshLabel
      let next_ ← freshLabel
      let entry := (← get).lines.size
      let outer := (← get).matchStack
      modify fun s => {s with matchStack := {subject,doneLabel := done_,nextLabel := next_} :: outer}
      block
      let ctx := (← get).matchStack.head!
      unless ctx.fallback.isSome do problem t "word match requires a default case"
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
          let value ← syntaxP (Surface.number key)
          if value > wordMax then problem key "integer does not fit in a word"
          literals := literals.map (·.push value)
          if i+1 == members.size then emit key.toSite ["eq",ctx.subject,toString value,"else",skip]
          else
            let next ← freshLabel
            emit key.toSite ["eq",ctx.subject,toString value,"->",enter,next]
            emit key.toSite [next ++ ":"]
        emit t.toSite [enter ++ ":"]
      else
        unless wild do
          let key ← operand
          literals := do return (← literals).push (← key.toNat?)
          emit t.toSite ["eq",ctx.subject,key,"else",skip]
        expect "=>"
      let updated := {ctx with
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
      modify fun s => {s with retryLabel := some again}
      block
      modify fun s => {s with retryLabel := outer}
    else if logical.isSome && t.text == "with" then
      discard take
      let consume ← accept "move"
      unless consume do expect "edit"
      let t ← name
      let root ← resolve t.text
      let some ty ← placeType root | problem t "expected a typed record place"
      let st ← get
      let fields ← liftM <| st.shapes.fields ty
      let bindings ← if ← accept "as" then do
        let site ← peek
        let mut pattern := #[]
        while (← peek).text != "{" do
          pattern := pattern.push (← if (← peek).text == ".." then take else name)
        let labels ← forwardPlaces site pattern.toList (fields.map fun f => site.toSite.token f.1) Token.text
        unless labels.length == fields.length do problem site "expected a binding for each field"
        pure (labels.map some)
      else pure (fields.map fun _ => none)
      -- A lexical pattern introduces its field before any assignment in its
      -- body. Such an assignment cannot introduce a procedure-wide word.
      for label in bindings.reduceOption do
        if (← get).inferredAt[label.text]?.any (· > t.line) then
          modify fun s => {s with
            inferredAt := s.inferredAt.erase label.text
            scopedWords := s.scopedWords.push label.text
            types := s.types.erase label.text
            scope := s.scope.erase label.text
            cursor := {s.cursor with placeNames := s.cursor.placeNames.erase label.text}}
      withScope do
        let mut parts := #[]
        for ((field,fieldTy),binding) in fields.zip bindings do
          let n ← match binding with
            | some label => do
              let dst ← resolve label.text
              if (← get).types.contains dst then pure dst else declare label fieldTy
            | none => freshSlot fieldTy
          parts := parts.push n
          modify fun s => {s with projections := s.projections.insert (t.text ++ "." ++ field) n}
        let record : OpenRecord := ⟨root,parts.toList,consume⟩
        emit t.toSite (["unpack",root] ++ record.parts)
        modify fun s => {s with opened := record :: s.opened}
        contents
        if !consume && (← fallsThrough) then emit t.toSite record.pack
        modify fun s => {s with opened := st.opened, projections := st.projections}
    else if logical.isSome && ["(","<"].contains next && (← get).calls.contains (← callTarget t.text) then
      if ← physicalArguments ((← get).calls.get! (← callTarget t.text)) then operation
      else
        discard <| expressionValue (← syntaxP Surface.expression)
        expect ";"
    else if t.text == "{" then block
    else if !(← structured? block) then
      if let some l := logical then
        let hyphenated := next == "-" && (← peekAt 1).column == t.column + t.text.length
        if !hyphenated && (next == ";" || ["+","-%","-","+%","*","*%","/","%","&","^","|","<<",">>","<<%",">>%","==","!=","<","<=",">",">="].contains next) then
          logicalExit (t.toSite.token "return") l
        else operation
      else operation

  private partial def contents : Compile Unit := do
    expect "{"
    while !(← accept "}") do
      if (← peek).text == "<eof>" then problem (← peek) "expected }"
      statement

  private partial def block : Compile Unit := withScope contents
end

/-- All operation semantics, slot lifetimes and entry/exit obligations are
    checked by ordinary Core admission after this structured body is lowered. -/
def lower (path : String) (file : Option String) (signature : Source.Signature)
    (tokens : Array Token) (logical : Option LogicalExits := none) (shapes : RecordShapes := {}) (calls : Callables := {}) (inferred : Array Token := #[])
    (groupFormals : List Source.Formal := []) (placeTypes : PlaceTypes := {}) (tables : Tables := {}) : Except String (Array Source.Line) := do
  let formals := signature.formals ++ groupFormals
  let scope := inferred.foldl (fun s n => s.insert n.text) (Std.HashSet.ofList (formals.map (·.name)))
  let types := inferred.foldl (fun s n => s.insert n.text "word")
    (Std.HashMap.ofList (formals.filterMap fun f => f.type.map fun ty => (f.name,ty)))
  let reserved := tokens.foldl (fun occupied t => occupied.insert (symbolText t)) scope
  let start := tokens[0]!.toSite
  let run : Compile Unit := do
    if logical.any (fun l => !l.clearFailure.isEmpty) then
      let label ← freshLabel
      modify fun s => {s with failureLabel := label}
    contents; expect "<eof>"
    if let some l := logical then
      let last := (← get).lines.back?.bind (·.words.head?)
      unless last == some "return" || last == some "jump" || last == some "fault" do
        for n in l.clearSuccess do emit start ["clear",n]
        emit start ["return","ok"]
      for (label,opened,target) in (← get).cleanupBodies do
        emit start [label ++ ":"]
        for record in opened do emit start record.pack
        emit start (if target.isEmpty then ["return","err"] else ["jump",target])
      let st ← get
      if !l.clearFailure.isEmpty && st.lines.any (fun line => line.words.getLast? == some st.failureLabel) then
        emit start [st.failureLabel ++ ":"]
        for n in l.clearFailure do emit start ["clear",n]
        emit start ["return","err"]
  let inferredAt := inferred.foldl (fun m n => m.insert n.text n.line) ({} : Std.HashMap String Nat)
  let (_,s) ← Pass.finish run {cursor := {path,tokens,placeNames := scope,logicalFrame := logical.isSome},signature,file,types,scope,reserved,logical,shapes,calls,tables,placeTypes,inferredAt}
  let locals := inferred.filterMap (fun n => if s.inferredAt.contains n.text then some (n.text ++ ":" ++ s.types[n.text]!) else none) ++ s.locals
  let mut lines := #[]
  if !locals.isEmpty then lines := lines.push ⟨start.line,"locals" :: locals.toList,file,start.column⟩
  if s.matchGuards.isEmpty then return lines ++ s.lines
  for h : i in [:s.lines.size] do
    if let some guardLines := s.matchGuards[i]? then lines := lines ++ guardLines
    lines := lines.push s.lines[i]
  return lines

end Vive.Surface.Frame
