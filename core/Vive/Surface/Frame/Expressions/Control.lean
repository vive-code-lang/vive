-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Expressions.Lower
import Vive.Surface.Frame.Logical.Traversal

/-! Lower conditions, guards and structured loops. -/

namespace Vive.Surface.Frame

open Expressions

/-- A tested method keeps the caller's named places on both exits. -/
def Callable.testedInputs (c : Callable) (xs : Array Expr) : Except String (Array Expr × List (String × String)) := do
  let mut args := xs
  let mut outputs := []
  for f in c.frame.formals.reverse do
    if f.live then continue
    let some (.name n) := args.back? | throw "supply a name for each vacant method argument"
    if n.text == ".." then
      if f.name == anonymousResult then throw "supply the anonymous result positionally"
      outputs := (f.name,f.name) :: outputs
    else
      args := args.pop
      outputs := (f.name,n.text) :: outputs
  return (args,outputs)

def testedMethod? (cursor : Cursor) : Option (Token × Array Expr × Cursor) := do
  let sel ← cursor.tokens[cursor.pos+1]?
  guard (sel.text == "." || sel.text == "[")
  let root := cursor.tokens[cursor.pos]!.text
  guard (cursor.hasPlace root || cursor.fieldNames.contains root)
  let .ok (.call t args) next := valueExpression 1 cursor | none
  guard (t.text.contains '.')
  return (t,args,next)

private def receiverBranch? (yes no : String) : Compile Bool := do
  let some (t,args,next) := testedMethod? (← get).cursor | return false
  if t.indexedMethod?.isNone && (← hasCall (Source.Targets.name (← callTarget t.text))) then return false
  let some call ← receiverCall? t args | return false
  modify fun s => {s with cursor := next}
  let (inputs,outputs) ← liftM (call.callee.testedInputs call.args)
  discard <| evaluator.callResults {call with args := inputs} none (test? := some ⟨outputs,yes,no⟩)
  return true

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
        if ← receiverBranch? accepted refused then return
        let (site,words) ← operationHead callOperands
        return ← emitBranch site words accepted refused
  evaluator.branch (← syntaxP valueExpression) yes no

/-- Use a guard's named continuation as the short-circuit destination. -/
def compoundGuard : Expr → Bool
  | .unary op e => op.text == "!" && compoundGuard e
  | .binary op .. => op.text == "&&" || op.text == "||"
  | _ => false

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
      return ← byteSet t.toSite (← evaluator.wordInput subject) literal none refusal
    if let (some inclusive, #[subject,.literal low lo,.literal high hi]) := (inclusiveRange? t.text,args) then
      if !negated && !(← canBeNegative subject) then
        let x ← evaluator.wordInput subject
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
  let x ← evaluator.wordInput e
  if let some zero ← signedZero? e.site x then
    Observe.test "!=" false x "0" none refusal[1]?
    return ← emit e.site (["eq",zero,"0"] ++ refusal)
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

/-- Collection traversal has a stable counter even if the body edits
    its named ordinal. Use that counter as the captured place index. -/
def PlaceBinding.element (root : Token) (fields : List String) (item : Token) : PlaceBinding :=
  {target := root, path := ".".intercalate (root.text :: fields), names := .alias item, items := [(.name item,[])]}

def bindPlaceNames (b : PlaceBinding) (indices : List PlaceIndex) (cells : Option Core.PackedFormat := none) : Compile Unit := do
  let s ← get
  let symbols := s.shapes.withSelections s.calls s.cursor.values? s.types s.bindings s.cursor.fieldNames s.cursor.procedureNames
  let base := s.path (selectedPath symbols b.path)
  let names ← match b.resolve s.calls s.shapes s.types s.cursor.fieldNames base indices cells with
    | .ok names => pure names
    | .error why => problem b.target why
  for (alias,path) in names do
    if (← get).scope.contains alias.text then problem alias s!"duplicate local '{alias.text}'"
    modify fun st => {(st.bindPlace alias.text path) with scope := st.scope.insert alias.text}

private structure Traversal where
  start : Expr
  limit : Expr
  bindItem : String → String → Compile Unit

private structure Elements where
  site : Site
  length : Expr
  bindItem : Bool → String → String → Compile Unit

/-- Resolve a named item independently of its traversal bounds. -/
private def elements? (ordinal : Option Token) (binding : Logical.ItemBinder)
    (input : Expr) (required : Bool) : Compile (Option Elements) := do
  let item := binding.item
  let mode := binding.mode
  let (loan,source) := match input with
    | .unary op src => if op.text == "&" then (some op,src) else (none,input)
    | _ => (none,input)
  let source ← match source with
    | .field owner tag => do
      if let some (base,member) ← packedMember? owner tag then
        if member.offset.isNone then
          pure (.field base {tag with text := member.format.spelling})
        else pure source
      else pure source
    | _ => pure source
  let ty ← fieldType? source
  let packed ← match source,ty with
    | .field base fmt, none => do
      -- An explicit layout traverses the backing bytes, even when the
      -- binding normally counts complete fields of a different width.
      let raw := if (← cellFormat? (← fieldType? base)).isSome then
          Expr.field base (base.site.token "bytes") else base
      pure ((PackedLayout.parse? fmt.text).map (fun l => (raw,l.bytes)))
    | _,_ => pure none
  let layout ← cellFormat? ty
  if mode == .fresh && !required && ordinal.isNone && loan.isNone && packed.isNone && layout.isNone &&
      (ty.bind (← get).shapes.indexed?).isNone then return none
  let cells ← if mode == .place && packed.isSome then
    (← get).calls.cellPlace? declaredByteType? source else pure none
  let collection := cells.elim source Prod.fst
  let some (root,path) := (placePath collection).orElse (fun _ => collection.namedSelector?)
    | problem item "expected a named collection"
  if item.text == root.text || ordinal.any (fun n => n.text == root.text || n.text == item.text) then
    problem item "traversal needs distinct index, item and collection names"
  let s := source.site
  let length := match packed with
    | none => Expr.field source (s.token "len")
    | some (base,width) => .binary (s.token "/") (.field base (s.token "len")) (.literalAt s width)
  let (elements,width) := match layout with
    | some fmt => (Expr.field source (s.token (if fmt.isPacket then "u8" else fmt.spelling)),fmt.layout.bytes)
    | none => (source,packed.elim 1 Prod.snd)
  let bindItem := fun bounded visible counter => do
    if mode == .place then
      if loan.isSome then problem item "expected an indexed place for a place binder"
      return ← bindPlaceNames (PlaceBinding.element root path item) [.saved counter] (cells.map Prod.snd)
    let i := Expr.name (ordinal.getD {item with text := visible})
    let at_ := fun key =>
      let cell := Expr.index elements s key
      loan.elim cell fun op => Expr.unary op cell
    let dst ← if mode == .assign then bindLocal item (← bindingType (at_ i))
      else declare item (← bindingType (at_ i))
    -- A full traversal supplies i < byteLength / width. This makes its
    -- product exact. An independent range needs a checked conversion.
    let key ← if width == 1 then pure i
      else if bounded then pure (Expr.name (s.token (← cellOffset s width visible)))
      else pure (.binary (s.token "*%") i (.literalAt s width))
    expressionTo dst (at_ key)
  return some ⟨s,length,bindItem⟩

/-- The first collection sets the extent. Its companions use the same
    absolute index and keep their own selection checks. -/
private def traversal? (inputs : Logical.TraversalHead) (input : Expr) : Compile (Option Traversal) := do
  if inputs.extent matches .interval .. then return none
  let {ordinal,first,companions,extent,..} := inputs
  let bounded := extent.bounds?.isSome
  let some head ← elements? ordinal first input (bounded || !companions.isEmpty) | return none
  let (start,limit) := extent.bounds?.getD (.literalAt head.site 0,head.length)
  let mut more := #[]
  for (item,src) in companions do
    let some next ← elements? ordinal item (← prepareSelection src) true
      | problem item.item "expected a named collection"
    more := more.push next
  let bindItem := fun visible counter => do
    head.bindItem bounded visible counter
    for next in more do next.bindItem true visible counter
  return some ⟨start,limit,bindItem⟩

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
    modify fun s => {s with cursor := {s.cursor with values? := s.shapes.withSelections s.calls s.cursor.values? s.types s.bindings s.cursor.fieldNames s.cursor.procedureNames}}

def filteredBody (body : Compile Unit) : Compile Unit := do
  let key ← peek
  if ← accept "where" then
    refreshSelections
    mark key.toSite (← conditionalBody key.toSite (scopedBody body))
  else body

/-- Parse a structured control statement. The supplied block reader owns lexical
    scope and can mix place operations and nested word control. -/
partial def structured? (block : Compile Unit) (itemBody : List PlaceBinding → Compile Unit) : Compile Bool := do
  let tok ← peek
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
      if (← peek).text == "if" then discard <| structured? block itemBody else block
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
    let binder := inputs.first.item
    let fields := inputs.fields
    let mode := inputs.first.mode
    let index := inputs.index
    let source ← prepareSelection inputs.source
    let cut ← if clipped source then byteExtent? source else pure none
    let source ← if cut.isSome then pure (.name (source.site.token (← expressionValue source))) else pure source
    let walk ← traversal? inputs source
    if mode == .place && walk.isNone then problem binder "expected a collection for place binding"
    if mode == .assign && walk.isNone then problem binder "expected a collection for assignment"
    if !fields.isEmpty && walk.isNone then problem binder "expected a record collection item"
    let hidden := inputs.ordinal.isNone && walk.isSome
    if let some (table,rowIndex) := (match source with
        | .index (.field (.name t) field) _ row => if walk.isNone && (inputs.extent matches .whole) && field.text == "rows" then some (t,row) else none
        | _ => none) then
      if (← nameType table.text).isSome then problem table "expected an immutable table"
      let some (.rows offsets) := (← get).tables[table.text]? | problem table "row iteration requires a table with offsets"
      let row ← expressionValue rowIndex
      let i ← freshWord
      let end_ ← freshWord
      emit s ["set",i,row]; emit s ["call",offsets,i,"?"]
      emit s ["add",end_,row,"1"]; emit s ["call",offsets,end_,"?"]
      withScope do
        let value ← declare index "word"
        let head ← freshLabel
        let stop ← freshLabel
        let advance ← freshLabel
        if (← get).observed.isSome then
          modify fun st => {st with observed := st.observed.map fun o =>
            {o with counts := o.counts.push ⟨index,row,end_,i,head,none,advance,stop,
              some (.index value), some (offsets,table.text)⟩}}
        mark s head; emit s ["lt",i,end_,"else",stop]
        emit s ["set",value,i]; emit s ["call",table.text,value,"?"]
        loopBody stop advance (itemBody [])
        mark s advance; emit s ["add",i,i,"1"]; jump s head; mark s stop
      return true
    let source := walk.elim source (·.start)
    let lower ← expressionValue source
    let upper ← freshWord
    let bound := match inputs.extent with
      | .interval stop => some stop
      | _ => walk.map (·.limit)
    let (first,view) ← if let some bound := bound then Observe.group do
      let first ← holdBefore source lower bound
      expressionTo upper bound
      pure (first,none)
    else do
      let some kind := (← placeType lower).bind (← get).calls.wordView?
        | problem index "expected a byte or word view"
      emit s [kind ++ ".len",upper,lower]
      pure ("0",some (kind,lower))
    withScope do
      let visible ← if hidden then freshWord else declare index "word"
      let i ← if hidden then pure visible else freshWord
      let test ← freshLabel
      let body ← freshLabel
      let advance ← freshLabel
      let stop ← freshLabel
      if (← get).observed.isSome then
        let item := match view with
          | none => RangeItem.index visible
          | some ("bytes",src) => .byte visible src
          | some (_,src) => .word visible src
        modify fun st => {st with observed := st.observed.map fun o =>
          {o with counts := o.counts.push ⟨index,first,upper,i,test,some body,advance,stop,if hidden then none else some item,none⟩}}
      emit s ["set",i,first]
      mark s test; emit s ["lt",i,upper,"->",body,stop]
      mark s body
      if let some (kind,src) := view then emit s [kind ++ ".load",visible,src,i,"?"]
      else if !hidden then emit s ["set",visible,i]
      if let some w := walk then w.bindItem visible i
      loopBody stop advance (itemBody fields)
      mark s advance; emit s ["add",i,i,"1"]; jump s test
      mark s stop
  | "break" | "continue" =>
    discard take
    let (stop,test,keep)::_ := (← get).loopTargets | problem tok "loop transfer outside a loop"
    expect ";"
    closeTo keep
    jump s (if tok.text == "break" then stop else test)
  | _ => return false
  return true

end Vive.Surface.Frame
