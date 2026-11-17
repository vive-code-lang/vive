-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions
import Vive.Source.Targets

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

/-- A range forwards matching place names in declaration order. Explicit
    operands before and after it keep their physical positions. -/
private def forwardPlaces (site : Token) (args fields : List String) : Compile (List String) := do
  let (before,rest) := args.span (· != "..")
  let after := rest.drop 1
  unless !after.contains ".." && before.length + after.length ≤ fields.length do
    problem site "expected one forwarded argument range within the declared places"
  return before ++ (fields.drop before.length).take (fields.length-before.length-after.length) ++ after

private def operation : Compile Unit := do
  let start ← peek
  let invoke ← accept "invoke"
  let op ← wordsUntil ["("]
  let args ← arguments
  let raw ← if invoke && args.contains ".." then do
    let some call ← lookupCall (start.toSite.token op) | problem start s!"unknown signature for {op}"
    let formals := call.frame.formals
    unless call.frame.entry.length == formals.length do problem start "forward named places from an expanded frame"
    forwardPlaces start args (formals.map (·.name))
    else if ["pack","unpack"].contains op && args.contains ".." then do
      let record :: parts := args | problem start "expected a record place"
      let some ty ← placeType record | problem start "forwarding requires a typed record place"
      let fields ← liftM <| (← get).shapes.fields ty
      pure (record :: (← forwardPlaces start parts (fields.map (·.1))))
    else pure args
  let words := if invoke then "call" :: op :: raw else op :: raw
  let targets := Source.Targets.indices words
  let mut out := #[]
  for (w,i) in words.zipIdx do
    out := out.push (← if i == 0 || targets.contains i then pure w else resolveArgument w)
  if ← accept "either" then
    expect ";"
    let next ← freshLabel
    emit start.toSite (out.toList ++ ["->",next,next])
    emit start.toSite [next ++ ":"]
  else
    let suffix ← continuation
    expect ";"
    emit start.toSite (out.toList ++ suffix)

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

private def logicalExit (t : Token) (exits : LogicalExits) : Compile Unit := do
  let failing := t.text == "fail"
  let destinations := if failing then exits.failure else exits.success
  if !(← accept ";") then
    let mut staged := #[]
    for n in destinations do
      if !staged.isEmpty then expect ","
      let e ← syntaxP Surface.expression
      if let .name src := e then
        if (← resolve src.text) == n then
          staged := staged.push (n,n)
          continue
      let ty := (← placeType n).getD "word"
      if ty != "word" then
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
        let tmp ← freshWord
        expressionTo tmp e
        staged := staged.push (n,tmp)
    expect ";"
    for (dst,src) in staged do
      if dst != src then
        emit t.toSite (if (← placeType dst) == some "word" then ["set",dst,src] else ["move",src,dst])
  for record in (← get).opened do
    if failing || !record.consume then emit t.toSite record.pack
  for n in (if failing then exits.clearFailure else exits.clearSuccess) do
    emit t.toSite ["clear",n]
  emit t.toSite ["return",if failing then "err" else "ok"]

private def returnHandler (t : Token) (exits : LogicalExits) : Compile String := do
  let handler ← freshLabel
  let after ← freshLabel
  emit t.toSite ["jump",after]
  emit t.toSite [handler ++ ":"]
  logicalExit (t.toSite.token "return") exits
  emit t.toSite [after ++ ":"]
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
  for e in exprs do
    let tmp ← freshWord
    expressionTo tmp e
    values := values.push tmp
  for (n,tmp) in names.toList.zip values.toList do
    let dst ← resolve n.text
    let dst ← if (← get).types.contains dst then pure dst else declare n "word"
    emit n.toSite ["set",dst,tmp]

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
      let n ← name; discard take
      if logical.any (fun l => l.readOnly.contains n.text) then problem n "assignment requires an edit parameter"
      let inferred := logical.isSome && !(← get).types.contains (← resolve n.text)
      let e ← syntaxP Surface.expression
      let dst ← if next == ":=" || inferred then declare n (← bindingType e) else resolve n.text
      expressionTo dst e
      expect ";"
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
      expect "return"
      let handler ← returnHandler t logical.get!
      modify fun s => {s with recoveryLabel := some (handler,s.opened.length)}
    else if logical.isSome && t.text == "match" && next != "(" then
      discard take
      let subject ← freshWord
      expressionInto subject
      let done_ ← freshLabel
      let next_ ← freshLabel
      let outer := (← get).matchStack
      modify fun s => {s with matchStack := ⟨subject,done_,next_,false⟩ :: outer}
      block
      unless (← get).matchStack.head!.exhaustive do problem t "word match requires a default case"
      modify fun s => {s with matchStack := outer}
      emit t.toSite [done_ ++ ":"]
    else if logical.isSome && t.text == "case" && next != "(" then
      discard take
      let ctx :: outer := (← get).matchStack | problem t "case must be inside match"
      if ctx.exhaustive then problem t "unreachable case after default"
      let wild ← accept "_"
      let skip ← freshLabel
      emit t.toSite [ctx.nextLabel ++ ":"]
      if !wild then
        let key ← operand
        emit t.toSite ["eq",ctx.subject,key,"else",skip]
      expect "=>"
      modify fun s => {s with matchStack := {ctx with nextLabel := skip,exhaustive := wild} :: outer}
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
      let bind ← accept "as"
      withScope do
        let mut parts := #[]
        for (field,fieldTy) in fields do
          let n ← if bind then do
              let label ← name
              let dst ← resolve label.text
              if (← get).types.contains dst then pure dst else declare label fieldTy
            else freshSlot fieldTy
          parts := parts.push n
          modify fun s => {s with projections := s.projections.insert (t.text ++ "." ++ field) n}
        let record : OpenRecord := ⟨root,parts.toList,consume⟩
        emit t.toSite (["unpack",root] ++ record.parts)
        modify fun s => {s with opened := record :: s.opened}
        contents
        if !consume && (← fallsThrough) then emit t.toSite record.pack
        modify fun s => {s with opened := st.opened, projections := st.projections}
    else if logical.isSome && ["(","<"].contains next && (← get).calls.contains t.text then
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
    (tokens : Array Token) (logical : Option LogicalExits := none) (shapes : RecordShapes := {}) (calls : Callables := {}) (inferred : Array String := #[])
    (groupFormals : List Source.Formal := []) (placeTypes : PlaceTypes := {}) : Except String (Array Source.Line) := do
  let formals := signature.formals ++ groupFormals
  let scope := inferred.foldl (fun s n => s.insert n) (Std.HashSet.ofList (formals.map (·.name)))
  let types := inferred.foldl (fun s n => s.insert n "word")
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
  let (_,s) ← Pass.finish run {cursor := {path,tokens,placeNames := scope,logicalFrame := logical.isSome},signature,file,types,scope,reserved,logical,shapes,calls,placeTypes,locals := inferred.map (· ++ ":word")}
  if s.locals.isEmpty then return s.lines
  return #[⟨start.line,"locals" :: s.locals.toList,file,start.column⟩] ++ s.lines

end Vive.Surface.Frame
