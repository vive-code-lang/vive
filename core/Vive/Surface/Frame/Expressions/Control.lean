-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Conditions
import Vive.Surface.Frame.Expressions.Lower
import Vive.Surface.Frame.Logical.Traversal

/-! Lower conditions, guards and structured loops. -/

namespace Vive.Surface.Frame

open Expressions

def condition (yes no : String) : Compile Unit := do
  if (← get).logical.isSome then
    let negated := (← peek).text == "!"
    let i := if negated then 1 else 0
    if (← peekAt i).text == "try" then
      let op := (← peekAt (i+1)).text
      if placeName op && !(negated && op == "in") then
        if negated then discard take
        discard take
        let (accepted,refused) := if negated then (no,yes) else (yes,no)
        if let some call ← logicalCall? true then
          discard <| evaluator.callResults call none (test? := some ⟨accepted,refused⟩)
          return
        let enclosing := (← get).closing
        let (site,words) ← operationHead callOperands
        return ← branchInputs site enclosing (emitBranch site words) accepted refused
  evaluator.branch (← syntaxP valueExpression) yes no

private def guardPredicate (e : Expr) (refusal : List String) : Compile Unit := do
  if let ["else",no] := refusal then
    if compoundGuard e then
      let yes ← freshLabel
      evaluator.branch e yes no
      return ← mark e.site yes
  let (predicate,negated) := match e with
    | .unary op inner => if op.text == "!" then (inner,true) else (e,false)
    | _ => (e,false)
  if let .call t args := predicate then
    if !negated && t.text == "in bytes" then
      let #[subject,.name literal] := args | problem t "expected a byte literal"
      return ← byteSet t.toSite (← evaluator.memberWord subject) literal none refusal
    if let (some inclusive, #[subject,.literal low lo,.literal high hi]) := (inclusiveRange? t.text,args) then
      if !negated && !(← canBeNegative subject) then
        let x ← evaluator.memberWord subject
        if lo > wordMax then problem (low.token "") "integer does not fit in a word"
        if hi > wordMax then problem (high.token "") "integer does not fit in a word"
        if hi < lo || (hi == lo && !inclusive) then return ← emit t.toSite (["lt","0","0"] ++ refusal)
        if lo != 0 then emit t.toSite (["lt",toString (lo-1),x] ++ refusal)
        let last := if inclusive then hi else hi-1
        return ← emit t.toSite (["le",x,toString last] ++ refusal)
    if t.text == "in []" && args.size > 1 then
      if negated then
        if let ["else",target] := refusal then
          let (signed,subject,members) ← evaluator.memberInputs args
          compareMembers t.toSite signed subject members target
          return
      else
        let (signed,subject,members) ← evaluator.memberInputs args
        let matched ← freshLabel
        compareMembers t.toSite signed subject members.pop matched
        memberTest t.toSite signed subject members.back! refusal
        return ← mark t.toSite matched
  if let .binary t lhs rhs := predicate then
    if let some cmp := comparison? t.text then
      let (a,b) ← evaluator.pair lhs rhs none true
      let (op,x,y) ← predicateOperands t.toSite cmp a b
      let guarded := fun words => do
        Observe.test t.text negated a b none refusal[1]?
        emit t.toSite (words ++ refusal)
      if cmp.reversed == negated then return ← guarded [op,x,y]
      if op == "lt" then return ← guarded ["le",y,x]
      if op == "le" then return ← guarded ["lt",y,x]
      let next ← freshLabel
      let reject ← match refusal with
        | ["else",label] => pure (some label)
        | _ => pure none
      let rejectAt := fun label => do
        Observe.test t.text negated a b (some next) (some label)
        emit t.toSite [op,x,y,"->",label,next]
      if let some label := reject then rejectAt label
      else
        let label ← freshLabel
        rejectAt label
        mark t.toSite label; emitFailure t.toSite
      mark t.toSite next
      return
  let x ← evaluator.conditionInput e
  Observe.test ">" false x "0" none refusal[1]?
  emit e.site (["lt","0",x] ++ refusal)

/-- Evaluate each predicate in order and stop at the first rejected guard. -/
def guardEdges : Compile Unit := do
  expect "guard"
  let first ← syntaxP valueExpression
  let mut conditions := #[first]
  while ← accept "," do conditions := conditions.push (← syntaxP valueExpression)
  if ← accept "->" then
    let yes ← name
    expect ","
    let no ← name
    expect ";"
    for e in conditions.pop do guardPredicate e ["else",no.text]
    return ← evaluator.branch conditions.back! yes.text no.text
  let refusal ← if ← accept "else" then pure ["else",(← name).text] else do
    let st ← get
    if let some target := st.recoveryLabel then
      pure ["else",← recoveryTarget target]
    else pure ["?"]
  expect ";"
  for e in conditions do guardPredicate e refusal

private def loopBody (stop next : String) (block : Compile Unit) : Compile Unit := do
  let outer := (← get).loopTargets
  modify fun s => {s with loopTargets := (stop,next,s.mark) :: outer}
  block
  modify fun s => {s with loopTargets := outer}

private abbrev Visits := RangeSeed (Compile Unit)

private inductive Items where
  | direct (seed : Visits)
  | indexed (length : Expr) (bindItem : Bool → String → Compile Unit)

/-- A single complete row advances the absolute payload offset. Paired
    sources and explicit bounds use one shared, row-relative cursor. -/
private def tableItems (s : Site) (ordinal : Option Token) (binding : Logical.ItemBinder)
    (payload : TableRead) (key : Expr) (indexed : Bool) : Compile Items := do
  let table := payload.target
  let .rows offsets := payload.kind
    | problem table "row iteration requires a table with offsets"
  let binder := binding.item
  if binding.mode == .place || !binding.fields.isEmpty then problem binder "a table row supplies word values"
  if binder.text == table.text || ordinal.any (fun n => n.text == binder.text || n.text == table.text) then
    problem binder "traversal needs distinct index, item and collection names"
  let row ← expressionValue key
  let base ← freshWord
  let stop ← freshWord
  let position ← (if indexed then none else ordinal).mapM fun n => do
    let next ← freshWord
    emit s ["set",next,"0"]
    return (← declare n "word",next)
  emit s ["set",base,row]; emit s ["call",offsets,base,"?"]
  emit s ["add",stop,row,"1"]; emit s ["call",offsets,stop,"?"]
  let assign := binding.mode == .assign
  let target := if assign then freshWord else declare binder "word"
  let load := fun value => do
    emit s ["call",table.text,value,"?"]
    if let some (dst,next) := position then
      emit s ["set",dst,next]; emit s ["add",next,next,"1"]
    if assign then expressionTo (← writablePlace binder) (.name (s.token value))
  if indexed then
    emit s ["sub",stop,stop,base]
    return .indexed (.name (s.token stop)) fun independent i => do
      if independent then emit s ["lt",i,stop,"?"]
      let dst ← target
      emit s ["add",dst,base,i]
      load dst
  let dst ← target
  let deliver := do emit s ["set",dst,base]; load dst
  return .direct ⟨row,stop,base,some (.index dst),deliver,some (offsets,table.text)⟩

/-- Resolve a named item independently of its traversal bounds. -/
private def elements (s : Site) (ordinal : Option Token) (binding : Logical.ItemBinder)
    (input : Expr) (required : Bool) : Compile Items := do
  if let .index (.field base field) _ key := input then
    if field.text == "rows" then
      if let some table ← indexedTable? base then return ← tableItems s ordinal binding table key required
  let item := binding.item
  let mode := binding.mode
  let (loan,source) := match input with
    | .unary op src => if op.text == "&" then (some op,src) else (none,input)
    | _ => (none,input)
  let ty ← fieldType? source
  let packed ← indexedBytes? source
  if mode == .fresh && !required && ordinal.isNone && loan.isNone && packed.isNone &&
      (ty.bind (← get).shapes.indexed?).isNone then
    let base ← expressionValue source
    let some kind := (← placeType base).bind (← get).calls.wordView?
      | problem item "expected a byte or word view"
    let limit ← freshWord
    emit s [kind ++ ".len",limit,base]
    let dst ← declare item "word"
    let i ← freshWord
    let value := if kind == "bytes" then RangeItem.byte dst base else .word dst base
    return .direct ⟨"0",limit,i,some value,emit s [kind ++ ".load",dst,base,i,"?"],none⟩
  let some (root,path) := (placePath source).orElse (fun _ => source.namedSelector?)
    | problem item "expected a named collection"
  if item.text == root.text || ordinal.any (fun n => n.text == root.text || n.text == item.text) then
    problem item "traversal needs distinct index, item and collection names"
  let s := source.site
  let length := Expr.field source (s.token "len")
  let width := (packed.bind (·.2.packedFormat?)).elim 1 (·.layout.bytes)
  let bindItem := fun independent counter => do
    if mode == .place then
      if loan.isSome then problem item "expected an indexed place for a place binder"
      return ← bindPlaceNames (PlaceBinding.element root path item) [.saved counter]
    let i := Expr.name (ordinal.getD {item with text := counter})
    let at_ := fun key =>
      let cell := Expr.index source s key
      loan.elim cell fun op => Expr.unary op cell
    let dst ← if mode == .assign then writablePlace item
      else declare item (← bindingType (at_ i))
    -- A full traversal supplies i < byteLength / width. This makes its
    -- product exact. An independent range needs a checked conversion.
    let key := if width == 1 || independent then i
      else (Expr.binary (s.token "*%") i (.literalAt s width)).atByte
    expressionTo dst (at_ key)
  return .indexed length bindItem

private def bounds (lo hi : Expr) : Compile (String × String) := do
  let value ← expressionValue lo
  let limit ← freshWord
  Observe.group do
    let first ← holdBefore lo value hi
    expressionTo limit hi
    return (first,limit)

/-- Capture a selected window once. An outer loan borrows each resident. -/
private def collection (input : Expr) : Compile Expr := do
  let capture := fun (src : Expr) => do return Expr.name (src.site.token (← expressionValue src))
  if clipped input then return ← capture input
  if let .unary op src := input then
    if clipped src then
      if op.text == "&" then return .unary op (← capture src)
      if op.text == "edit" then return ← capture input
  return input

/-- Only a whole traversal checks every length before binding the items.
    An explicit range leaves each access to check its own index. -/
private def visits (s : Site) (h : Logical.TraversalHead) : Compile Visits := do
  let src ← prepareSelection h.source
  let binder := h.first.item
  if let .interval stop _ := h.extent then
    if h.first.mode != .fresh || !h.fields.isEmpty then problem binder "numeric range needs a fresh index"
    let (first,limit) ← bounds src stop
    let dst ← declare binder "word"
    let i ← freshWord
    return ⟨first,limit,i,some (.index dst),emit s ["set",dst,i],none⟩
  let over := h.extent.bounds?
  match ← elements s h.ordinal h.first (← collection src) (over.isSome || !h.companions.isEmpty) with
  | .direct seed => return seed
  | .indexed length readFirst =>
    let (lo,hi) := over.getD (.literalAt src.site 0,length)
    let whole ← if over.isSome then pure none else some <$> bounds lo hi
    let mut items := #[readFirst]
    for (item,input) in h.companions do
      let .indexed len readNext ← elements s h.ordinal item (← collection (← prepareSelection input)) true
        | problem item.item "expected a named collection"
      if let some (_,limit) := whole then emit len.site ["eq",limit,← expressionValue len,"?"]
      items := items.push readNext
    let (first,limit) ← whole.elim (bounds lo hi) pure
    let ordinal ← h.ordinal.mapM (declare · "word")
    let i ← freshWord
    let deliver := do
      if let some dst := ordinal then emit s ["set",dst,i]
      for readItem in items do readItem over.isSome i
    return ⟨first,limit,i,ordinal.map RangeItem.index,deliver,none⟩

/-- Count ranges, collections and table rows share the same test,
    continue edge and last-iteration rule. -/
private def counted (s : Site) (h : Logical.TraversalHead) (body : Compile Unit) : Compile Unit := withScope do
  let seed ← visits s h
  let i := seed.cursor
  let test ← freshLabel
  let enter ← freshLabel
  let advance ← freshLabel
  let stop ← freshLabel
  let inclusive := h.extent.inclusive
  if (← get).observed.isSome then
    modify fun st => {st with observed := st.observed.map fun o =>
      {o with counts := o.counts.push (seed.describe h.index inclusive test enter advance stop)}}
  if seed.tables.isNone then emit s ["set",i,seed.first]
  mark s test
  emit s [if inclusive then "le" else "lt",i,seed.limit,"->",enter,stop]
  mark s enter
  seed.deliver
  loopBody stop advance body
  mark s advance
  if inclusive then emit s ["lt",i,seed.limit,"else",stop]
  emit s ["add",i,i,"1"]
  jump s test
  mark s stop

/-- Emit the selected body and return the label for the alternative. -/
private def conditionalBody (site : Site) (block : Compile Unit) : Compile String := do
  let yes ← freshLabel
  let no ← freshLabel
  condition yes no
  mark site yes
  block
  return no

def refreshSelections : Compile Unit := do
  if (← get).cursor.values?.any (·.selected?.isSome) then
    modify fun s => {s with cursor := {s.cursor with values? := s.shapes.withSelections s.cursor.values? s.types s.bindings s.cursor.fieldNames}}

def filteredBody (body : Compile Unit) : Compile Unit := do
  let key ← peek
  if ← accept "where" then
    refreshSelections
    mark key.toSite (← conditionalBody key.toSite (scopedBody body))
  else body

/-- Parse a structured control statement. The supplied block reader owns lexical
    scope and can mix place operations and nested word control. -/
partial def structured? (tok : Token) (block : Compile Unit) (itemBody : List PlaceBinding → Compile Unit) : Compile Bool := do
  let s := tok.toSite
  match tok.text with
  | "if" =>
    discard take
    let no ← conditionalBody s block
    if ← accept "else" then
      let fall ← fallsThrough
      let done_ ← freshLabel
      if fall then jump s done_
      mark s no
      let next ← peek
      if next.text == "if" then discard <| structured? next block itemBody else block
      if fall then mark s done_
    else mark s no
  | "repeat" =>
    if !(← get).logical.isSome then return false
    discard take
    let body ← freshLabel
    let test ← freshLabel
    let stop ← freshLabel
    let count ← if (← peek).text == "{" then pure none else do
      let left ← freshWord
      expressionInto left
      emit s ["lt","0",left,"else",stop]
      pure (some left)
    mark s body
    loopBody stop test block
    mark s test
    if let some left := count then
      emit s ["sub",left,left,"1"]
      emit s ["eq",left,"0","->",stop,body]
    else
      expect "until"
      loopBody stop test (condition stop body)
      expect ";"
    mark s stop
  | "while" =>
    discard take
    let test ← freshLabel
    let body ← freshLabel
    let stop ← freshLabel
    mark s test
    loopBody stop test do
      condition body stop
      mark s body
      block
    if ← fallsThrough then jump s test
    mark s stop
  | "for" =>
    discard take
    let inputs ← syntaxP (Logical.traversalHead (← get).logical.isSome)
    counted s inputs (itemBody inputs.fields)
  | "break" | "continue" =>
    unless (← peekAt 1).text == ";" do return false
    discard take
    let (stop,test,keep)::_ := (← get).loopTargets | problem tok "loop transfer outside a loop"
    expect ";"
    closeTo keep
    jump s (if tok.text == "break" then stop else test)
  | _ => return false
  return true

end Vive.Surface.Frame
