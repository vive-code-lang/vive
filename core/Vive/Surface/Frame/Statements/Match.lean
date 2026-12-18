-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Lower
import Vive.Surface.Frame.LiteralWindow
import Vive.Surface.Frame.Open

/-! Dispatch byte strings by length, variants by tag and scalar arms by value. -/
namespace Vive.Surface.Frame.Statements

open Expressions (mark jump)

private structure MatchContext where
  subject : String
  mode : MatchKey
  doneLabel : String
  nextLabel : String
  fallback : Option String := none
  seenBool : Option Nat := none
  literals : Option (List Nat) := some []
  results : Option (List (List Nat)) := some []
  arms : Nat := 0
  joins : Bool := false
  family : Option (String × CodeGroup) := none
  deriving Inhabited

/-- Literal alternatives in one arm share its body and continuation. -/
private def bytePatterns : Compile (Array Token) := do
  let mut members := #[← take]
  while ← accept "|" do members := members.push (← take)
  expect "=>"
  return members

private def encodeKey (bias : UInt64) (site : Site) (dst src : String) : Compile Unit := do
  emit site ["int.bits",dst,src]
  if bias != 0 then emit site ["add",dst,dst,toString bias]

/-- Keep the numeric key for the literal window while spelling the
    branch operand. Computed keys keep the source evaluation order. -/
private def keyValue (ctx : MatchContext) (t : Token) (grouped : Bool) : Compile (String × Option Nat) := do
  if grouped && t.text == "=>" then problem t "expected a literal after '|'"
  let e ← if (ctx.mode matches .boolean) && (t.text == "true" || t.text == "false") &&
             (← peekAt 1).text == "=>" then
      pure (.boolean (← take).toSite (t.text == "true"))
    else syntaxP (matchKeyExpression ctx.family)
  if !integerAtom e && (grouped || ctx.family.isSome || (← peek).text == "|") then
    problem t "invalid numeric literal in match alternatives"
  let typed := fun ty => do
    let slot ← freshSlot ty
    expressionTo slot e
    pure slot
  match ctx.mode with
  | .boolean =>
    if let .boolean _ b := e then return if b then ("1",some 1) else ("0",some 0)
    if integerAtom e then problem t "use true or false for a Boolean literal"
    return (← Expressions.evaluator.conditionInput e,none)
  | .word =>
    if negativeAtom e then problem t "a negative label requires a signed integer selector"
    if let .literal _ n := e then
      if n > wordMax then problem t "integer does not fit in a word"
      return (toString n,some n)
    let value ← expressionValue e
    return (value,value.toNat?)
  | .encoded ty _ bias =>
    match ctx.mode.literal? e with
    | .ok (some n) => return (toString n,some n)
    | .error why => problem t why
    | .ok none =>
      let value ← typed ty
      let bits ← freshWord
      encodeKey bias e.site bits value
      return (bits,none)
  | .generic ty =>
    let value ← typed ty
    let test ← freshSlot "bool"
    emit e.site ["int.eq",test,ctx.subject,value]
    return (← boolWord e.site test,none)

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
    if ← accept "<indent>" then depth := depth + 1
    else if ← accept "<dedent>" then depth := depth - 1
    else break
  return depth

/-- Byte literals of different lengths cannot match the same view. Dispatch
    on its extent once, then test same-length arms in their authored order. -/
private def byteMatch (site : Site) (subject : String) (body : Compile Unit) (total : Bool) : Compile Unit := do
  expect "<indent>"
  let choose ← freshLabel
  let done_ ← freshLabel
  jump site choose
  let mut arms : Std.HashMap Nat (Array (Token × String)) := {}
  let mut defaultArm := none
  let mut joins := false
  let mut depth := 1
  repeat
    depth ← armDepth depth
    if depth == 0 then break
    expect "case"
    let members ← bytePatterns
    if defaultArm.isSome then problem members[0]! "unreachable case after default"
    let target ← freshLabel
    for pattern in members do
      if pattern.text == "_" then
        syntaxP (requireLexical pattern)
        unless members.size == 1 do problem pattern "the default must be a separate match arm"
        defaultArm := some target
      else
        let bytes ← liftM <| Core.ByteLiterals.decode pattern.text
        arms := arms.alter bytes.size fun bucket => some ((bucket.getD #[]).push (pattern,target))
    mark members[0]!.toSite target
    body
    if ← fallsThrough then
      jump site done_
      joins := true
  if arms.isEmpty && defaultArm.isNone then problem (site.token "match") "expected a match arm"
  if total && defaultArm.isNone then problem (site.token "match") "a byte match value needs a final '_' arm"
  let fallback := defaultArm.getD done_
  mark site choose
  let count ← freshWord
  let equal ← freshWord
  emit site ["bytes.len",count,subject]
  let ordered := arms.keysArray.qsort (· < ·)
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
    jump site fallback
    mark site next
  jump site fallback
  if joins || defaultArm.isNone then mark site done_

/-- A closed match binds each payload in a fresh lexical scope. -/
private def closedArms (site : Site) (block : Compile Unit) (head : Compile Token)
    (bind : Token → Compile α) : Compile (Array α) := do
  let done_ ← freshLabel
  expect "<indent>"
  let mut arms := #[]
  let mut joins := false
  let mut depth := 1
  repeat
    depth ← armDepth depth
    if depth == 0 then break
    discard <| accept "case"
    let tag ← head
    let (arm,more) ← withScope do
      let keep ← State.mark <$> get
      let arm ← bind tag
      expect "=>"
      block
      let more ← fallsThrough
      if more then
        if (← get).mark != keep then closeTo keep
        jump site done_
      pure (arm,more)
    joins := joins || more
    arms := arms.push arm
    discard <| accept ","
  if joins then mark site done_
  return arms

@[specialize] private def exhaustive (site : Site) (kind : String) (keys : Array String)
    (written : Array (Token × α)) (keyOf : Token → α → String) : Compile Unit := do
  let types := (← get).calls.nominals
  let mut seen : Std.HashSet String := {}
  for (tag,payload) in written do
    let key := keyOf tag payload
    if seen.contains key then problem tag s!"duplicate {types.visible kind} arm '{key}'"
    seen := seen.insert key
  for key in keys do
    unless seen.contains key do problem (site.token "match") s!"missing {types.visible kind} arm '{key}'"

private def variantMatch (site : Site) (subject : String) (v : VariantShape)
    (block : Compile Unit) : Compile Unit := do
  let shapes := (← get).shapes
  let at_ := (← get).lines.size
  unless v.shared do captureUse subject .take
  emit site ["match",subject]
  let types := (← get).calls.nominals
  let arms ← closedArms site block name fun tag => do
    let fields ← match v.fields tag.text types.visible with
      | .ok fields => pure fields
      | .error reason => problem tag reason
    let target ← freshLabel
    mark tag.toSite target
    let mut payload := #[]
    let bindings ← matchLabels tag fields
    for ((_,field),binding) in fields.zip bindings do
      let field := shapes.caseType v.value v.shared field
      let dst ← if binding.text == "_" then do
          let temp ← freshSlot field
          emit binding.toSite ["drop",temp]
          pure temp
        else declare binding field
      payload := payload.push dst
    return (tag,tag.text :: payload.toList ++ ["->",target])
  exhaustive site v.name v.cases.keysArray arms fun tag _ => tag.text
  let dispatch := "match" :: Core.Syntax.Variants.matchArgs subject (arms.toList.map Prod.snd)
  modify fun s => {s with lines := s.lines.modify at_ fun l => {l with content := .text dispatch}}

open Expressions (PreparedCall)

private def matchedCall : Compile ResolvedCall := do
  let start ← peek
  let .call t args ← syntaxP (valueExpression (Surface.Parser.power "|" + 1))
    | problem start "expected a procedure call"
  let some call ← resolveCall? t args false | problem t s!"unknown procedure '{t.text}'"
  return call

private def exitPattern (call : PreparedCall) (tag : Token) : Compile (List (Token × String)) := do
  unless tag.text == "ok" || tag.text == "err" do problem tag "expected ok or err"
  let fields := call.fields (tag.text == "ok")
  let names ← matchLabels tag fields
  if names.any (·.text == anonymousResult) then problem tag "bind the anonymous result positionally"
  return names.zip (fields.map Prod.snd)

/-- Route each ordinary outcome to its own checked continuation. A refused
    launch still owns both sets of inputs, including computed temporaries. -/
private def callMatch (site : Site) (parallel : Bool) (block : Compile Unit) : Compile Unit := do
  let enclosing := (← get).closing
  let first ← matchedCall
  let peer? ← if parallel then do expect "|"; some <$> matchedCall else pure none
  let fields := WorkerField.edits (α := String) (← get).path
  let cuts? : Option Expressions.WorkerCaptures := peer?.map fun b =>
    {fields := fields first.args ++ fields b.args}
  let t := first.target
  let left ← Expressions.evaluator.prepareCall first none (captures? := cuts?)
  let order := if parallel then #["ok, ok","ok, err","err, ok","err, err","unstarted"] else #["ok","err"]
  let targets ← order.mapM fun _ => freshLabel
  let right? ← if let some peer := peer? then do
      let a ← left.worker t
      let right ← Expressions.evaluator.prepareCall peer none (captures? := some left.captures)
      let b ← right.worker peer.target
      let jobs ← Expressions.parallelWorkers t a b
      emit site ("parallel" :: jobs ++ ["->"] ++ targets.toList)
      pure (some right)
    else do
      left.branch t targets[0]! targets[1]!
      pure none
  modify fun s => {s with closing := enclosing}
  let outcome := do
    let tag ← peek
    syntaxP Surface.takeKeyword
    pure tag
  let written ← closedArms site block outcome fun first => do
    let mut key := first.text
    let mut bindings := []
    unless parallel && key == "unstarted" do
      bindings ← exitPattern left first
      if let some right := right? then
        expect ","
        let second ← outcome
        key := key ++ ", " ++ second.text
        bindings := bindings ++ (← exitPattern right second)
    mark first.toSite targets[order.idxOf key]!
    if key == "unstarted" then
      right?.forM (·.release true)
      left.release true
    else
      let pending ← left.retain (first.text == "ok")
      if let some right := right? then (← right.retain (key.endsWith "ok")).release
      pending.release
    for (label,slot) in bindings do
      if label.text == "_" then emit label.toSite ["drop",slot]
      else nameLocal label slot
    return (first,key)
  exhaustive site "exit" order written fun _ key => key

private def readCase (t : Token) (ctx : MatchContext) (block : Compile Unit) : Compile MatchContext := do
  if ctx.fallback.isSome then
    problem t (if ctx.mode matches .boolean then "unreachable Boolean arm" else "unreachable case after default")
  let skip ← freshLabel
  mark t.toSite ctx.nextLabel
  let mut wild ← accept "_"
  let mut seenBool := ctx.seenBool
  -- A generic key yields the Boolean test for the captured selector.
  let subject := if ctx.mode matches .generic _ then "1" else ctx.subject
  -- The guard depends only on membership and count. Prepend while the
  -- enclosing state still holds the previous collection of keys.
  let mut literals := ctx.literals
  unless wild do
    let mut enter := none
    repeat
      let tag ← peek
      let (key,value) ← keyValue ctx tag enter.isSome
      if ctx.mode matches .boolean then
        if let some b := value then
          if seenBool == some b then problem tag "unreachable Boolean arm"
          -- After the opposite literal missed, only this value remains.
          if seenBool.isSome then
            wild := true
            break
          seenBool := some b
      literals := literals.bind fun keys => value.map (· :: keys)
      if !(← accept "|") then
        emit tag.toSite ["eq",subject,key,"else",skip]
        if let some target := enter then mark t.toSite target
        break
      if enter.isNone then enter := some (← freshLabel)
      let next ← freshLabel
      emit tag.toSite ["eq",subject,key,"->",enter.get!,next]
      mark tag.toSite next
  expect "=>"
  let logical := (← get).logical
  let cursor := (← get).cursor
  let updated := {ctx with
    results := if literals.isNone then none else
      ctx.results.bind (fun prev => (literalResults? logical cursor).map (· :: prev))
    nextLabel := skip
    seenBool
    literals
    arms := if wild then ctx.arms else ctx.arms+1
    fallback := if wild then some ctx.nextLabel else none}
  block
  let more ← fallsThrough
  if more then jump t.toSite ctx.doneLabel
  return {updated with joins := updated.joins || more}

def readMatch (t : Token) (block : Compile Unit) (total := false) : Compile Unit := do
  syntaxP takeKeyword
  if placeWord (← peekAt 1).text then
    if ← accept "try" then return ← callMatch t.toSite false block
    if ← accept "parallel" then return ← callMatch t.toSite true block
  let source ← syntaxP valueExpression
  let input ← Expressions.bindingHint true source
  let ty := unanchored input
  if ty == "bytes" || ty == "mutbytes" then
    return ← byteMatch t.toSite (← expressionValue source) block total
  if let some v := (← get).shapes.variant? input then
    return ← variantMatch t.toSite (← expressionValue source) v block
  let family ← if ← accept "as" then do
      let label ← syntaxP Surface.reference
      pure (some (label.text, ← findFamily label))
    else pure none
  let s ← get
  let mode := s.shapes.matchKey ty s.calls.storageType?
  let subject ← freshSlot mode.captureType
  if let .encoded valueType _ bias := mode then
    let v ← Expressions.evaluator.word source (some valueType)
    encodeKey bias source.site subject v
  else expressionTo subject source
  let done_ ← freshLabel
  let next_ ← freshLabel
  let entry := (← get).lines.size
  let literals := if mode matches .boolean then none else some []
  let mut ctx : MatchContext := {subject, mode, family, literals, doneLabel := done_, nextLabel := next_}
  expect "<indent>"
  let mut depth := 1
  repeat
    depth ← armDepth depth
    if depth == 0 then break
    let head ← take
    unless head.text == "case" do problem head "expected a match arm"
    syntaxP (requireLexical head)
    ctx ← readCase head ctx block
  if ctx.fallback.isNone then
    if ctx.arms == 0 then problem t "expected a match arm"
    if total then
      if mode matches .boolean then problem t (if ctx.seenBool == some 0 then "missing true arm" else "missing false arm")
      problem t "a numeric match value needs a final '_' arm"
    mark t.toSite ctx.nextLabel
  matchGuard t.toSite entry {ctx with nextLabel := next_}
  if ctx.joins || ctx.fallback.isNone then mark t.toSite done_

end Vive.Surface.Frame.Statements
