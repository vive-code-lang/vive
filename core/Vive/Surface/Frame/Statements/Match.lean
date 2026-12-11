-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Lower
import Vive.Surface.Frame.LiteralWindow

/-! Dispatch byte strings by length, variants by tag and scalar arms by value. -/
namespace Vive.Surface.Frame.Statements

open Expressions (mark jump)

/-- Literal alternatives in one arm share its body and continuation. -/
private def patterns : Compile (Array Token) := do
  let mut members := #[← take]
  while ← accept "|" do members := members.push (← take)
  expect "=>"
  return members

/-- Resolve names only in the arm labels of this match. The subject and
    arm bodies retain the enclosing scope. -/
private def literal (ctx : MatchContext) (key : Token) : Compile Nat := do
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
  jump site choose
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
        arms := arms.alter bytes.size fun bucket => some ((bucket.getD #[]).push (pattern,target))
    mark members[0]!.toSite target
    body
    if ← fallsThrough then jump site done_
  if arms.isEmpty && defaultArm.isNone then problem (site.token "match") "expected a match arm"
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
  mark site done_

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
    mark tag.toSite target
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
      if ← fallsThrough then jump site done_
      pure payload
    arms := arms.push (tag.text :: payload.toList ++ ["->",target])
    discard <| accept ","
  let dispatch := ["match",subject] ++ List.intercalate ["|"] arms.toList
  modify fun s => {s with lines := s.lines.modify at_ fun l => {l with content := .text dispatch}}
  mark site done_

def readMatch (t : Token) (arms block : Compile Unit) : Compile Unit := do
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
  scopedBody arms
  let ctx := (← get).matchStack.head!
  if ctx.fallback.isNone then
    if let some row := ctx.outsideArm then problem row "expected a match arm"
    if ctx.arms == 0 then problem t "expected a match arm"
    mark t.toSite ctx.nextLabel
  matchGuard t.toSite entry {ctx with nextLabel := next_}
  modify fun s => {s with matchStack := outer}
  mark t.toSite done_

def readCase (t : Token) (block : Compile Unit) : Compile Unit := do
  discard take
  let ctx :: outer := (← get).matchStack | problem t "case must be inside match"
  if ctx.fallback.isSome then problem t "unreachable case after default"
  let skip ← freshLabel
  mark t.toSite ctx.nextLabel
  let wild ← accept "_"
  -- The guard depends only on membership and count. Prepend while the
  -- enclosing state still holds the previous collection of keys.
  let mut literals := ctx.literals
  if !wild && (← peekAt 1).text == "|" then
    let members ← patterns
    let enter ← freshLabel
    for (key,i) in members.toList.zipIdx do
      let value ← literal ctx key
      literals := literals.map (value :: ·)
      if i+1 == members.size then emit key.toSite ["eq",ctx.subject,toString value,"else",skip]
      else
        let next ← freshLabel
        emit key.toSite ["eq",ctx.subject,toString value,"->",enter,next]
        mark key.toSite next
    mark t.toSite enter
  else
    unless wild do
      let key ← if ctx.family.isNone then operand else do pure (toString (← literal ctx (← take)))
      literals := literals.bind fun keys => key.toNat?.map (· :: keys)
      emit t.toSite ["eq",ctx.subject,key,"else",skip]
    expect "=>"
  let logical := (← get).logical
  let cursor := (← get).cursor
  let updated := {ctx with
    results := ctx.results.bind (fun prev => (literalResults? logical cursor).map (· :: prev))
    nextLabel := skip
    literals
    arms := if wild then ctx.arms else ctx.arms+1
    fallback := if wild then some ctx.nextLabel else none}
  modify fun s => {s with matchStack := updated :: outer}
  block
  if ← fallsThrough then jump t.toSite ctx.doneLabel

end Vive.Surface.Frame.Statements
