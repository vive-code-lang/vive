-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Arguments
import Vive.Surface.Syntax.Equality
import Vive.Surface.Frame.OperandHints
import Vive.Surface.Frame.Expressions.Emit
import Vive.Surface.Frame.Expressions.FloatConstant

/-! Construct aggregates, retaining earlier fields if a later field refuses. -/

namespace Vive.Surface.Frame.Expressions

/-- A published loan keeps its lender when temporary operand cleanup
    ends. Fresh IDs prevent reuse of a refusal route through those operands. -/
def retainLenders (enclosing held : List Close) : Compile Unit := do
  modify fun s => {s with closing := enclosing}
  for step in held.reverse do closeOnExit step.site step.words

/-- Refusal during operand evaluation unwinds earlier acquisitions.
    A choice arm keeps only the slots reserved to back its result. -/
def stageOperands (build : Compile α) (arm := false) : Compile α := do
  let enclosing := (← get).closing
  let since := (← get).lastClose
  let operands ← build
  let st ← get
  if st.mark > since then
    let (held,done) := stagedLenders st.closing since arm st.choiceLenders?
    for step in done do emit step.site step.words
    retainLenders enclosing held
  return operands

private def retainField (s : Site) (ty value : String) (onSuccess := false) : Compile String := do
  let ctx ← get
  unless ctx.calls.canForget ctx.shapes ty do
    closeOnExit s ["drop",value] onSuccess
  return value

def lendTemporary (s : Site) (ty home : String) (dest : Option String) : Compile String := do
  if dest.isNone then return home
  assignSlot s dest (← retainField s ty home true)

partial def zeroField (s : Site) (layout : ZeroShape) (dest : Option String := none) : Compile String := do
  let out ← if let some dst := dest then pure dst else freshSlot layout.ty
  match layout with
  | .scalar _ .boolean => emit s ["bool-set",out,"false"]
  | .scalar _ .word => emit s ["set",out,"0"]
  | .scalar _ k =>
    let fp := ((← get).shapes.floatSpelling? k).isSome
    emit s [if fp then "fp.from_bits" else "int.set",out,"0"]
  | .factory _ ctor => emit s ["call",ctor,out,"?"]
  | .store _ kind => emit s [kind ++ ".init",out,"0","?"]
  | .array _ child => emit s ["array.fill",out,← zeroField s child]
  | .freshArray ty child =>
    let cursor ← freshSlot ("array<" ++ ty ++ ",prefix>")
    let again ← freshLabel
    emit s ["array.begin",cursor]
    mark s again
    -- A refused put leaves the fresh element and the prefix live.
    stageOperands do
      closeOnExit s ["drop",cursor] false
      let item ← zeroField s child
      closeOnExit s ["drop",item] false
      emit s ["prefix.put",cursor,item,"?"]
    emit s ["array.close",out,cursor,"else",again]
  | .record _ members =>
    let operands ← stageOperands <| members.mapM fun child => do
      retainField s child.ty (← zeroField s child)
    emit s (["pack",out] ++ operands)
  return out

def producerType? (s : State) (t : Token) (args : Array Expr)
    (query : ProducerQuery := .ordinary) : Option ProducerType := do
  let prior ← s.producers[(t.line,t.column,query)]?
  guard (prior.token == t && decide (prior.operands = args))
  return prior

/-- Written arguments can leave a field open. Keep this answer
    separate from an ordinary query, which can default that field. -/
private def writtenCall (t : Token) (args : Array Expr) (key : WrittenQuery)
    (query : Compile OperandType) : Compile OperandType := do
  let written := ProducerQuery.written key
  if let some old := producerType? (← get) t args written then return old.known
  let ty ← query
  -- A conversion or explicit constructor already spells out its result.
  if ty.spelling? == some t.text then return ty
  modify fun s => {s with producers := s.producers.insert (t.line,t.column,written) ⟨t,args,ty,none,none⟩}
  return ty

private def workerCall (t : Token) (args : Array Expr) (read : Bool)
    (build : Compile (Option TypeNet.Producer)) : Compile (Option TypeNet.Producer) := do
  let query := ProducerQuery.worker read
  if let some old := producerType? (← get) t args query then return old.worker?
  let plan ← build
  modify fun s => {s with producers := s.producers.insert (t.line,t.column,query) ⟨t,args,⟨none,.typed⟩,none,plan⟩}
  return plan

@[inline] def operandContext (ctx : State) : OperandContext Compile :=
  ⟨ctx.calls,ctx.shapes,ctx.logical.inputGroups,ctx.shapes.placeEvidence ctx.inputViews.lookup,callAt,writtenCall,workerCall,none⟩

def operandHints (ctx : State) (hint : Expr → Compile String) : OperandHints Compile Expr :=
  ⟨{operandContext ctx with valueType? := some hint},id,hint⟩

def operandLift (t : Token) : MonadLiftT (Except String) Compile :=
  ⟨fun r => match r with | .ok x => pure x | .error why => problem t why⟩

def arrayType (hint : Expr → Compile String) (t : Token) (args : Array Expr) : Compile String := do
  letI := operandLift t
  (operandHints (← get) hint).arrayType args.toList

def recordItems (hint : Expr → Compile String) (t : Token) (args : Array Expr) (ty : String) (record : NamedConstructor) :
    Compile (String × List (Expr × String)) := do
  let ctx ← get
  let expand := fun fields defaults => do
    let target := constructorCall? defaults
    let args ← if args.any (fun e => (operandRange? e).isSome) then
      expandArguments t args.toList fields (·.1) (target := target)
      else pure args.toList
    let args ← match constructorOperands t.toSite defaults fields args id (fun _ e => e) id with
      | .ok xs => pure xs
      | .error msg => problem t msg
    pure args
  letI := operandLift t
  record.prepare ty (operandHints ctx hint) expand

/-- Evaluate fields from left to right before packing. A named moved field
    stays in its source until every fallible operand has succeeded. -/
def construct? (evalField : Expr → Option String → Compile String) (row hint : Expr → Compile String)
    (t : Token) (args : Array Expr) (expected : Option String)
    (dest : Option String) (bare? : Option (String × NamedConstructor) := none) :
    Compile (Option String) := do
  let ctx ← get
  let cached := if expected.isNone then producerType? ctx t args else none
  let expected ← if t.text == "[]" && expected.isNone then
    some <$> (cached.bind (·.known.spelling?)).elim (arrayType hint t args) pure
    else pure expected
  let known := bare?.map fun (ty,k) => (ty, ConstructorFields.named k)
  let some (ty,layout) := known <|> constructorType? ctx.shapes ctx.calls t expected | do
    if t.text == "." then problem t ".(...) needs an expected numeric, record or fixed array type"
    if t.text == "[]" then problem t "[...] needs a fixed array or a shared sequence type"
    return none
  let (ty,tag,items) ← match layout with
    | .named record =>
      let (ty,items) ← match cached with
        | some ⟨_,_,⟨some name,_⟩,some fields,_⟩ => pure (name,fields)
        | _ => recordItems hint t args ty record
      pure (ty,record.tag,items)
    | .elements count elem =>
      let n := count.getD args.size
      if n == 0 then problem t "a fixed array needs at least one element"
      let ty := if count.isSome then ty else ctx.calls.spelling (.array n elem)
      unless args.size == n && !args.any rangeArgument do problem t s!"{ty} requires {n} positional elements"
      let field := ctx.calls.spelling elem
      pure (ty,none, args.toList.map (·, field))
    | .byteTable =>
      let rows ← args.toList.mapM row
      let home ← freshWord
      emit t.toSite ["set",home,toString rows.length]
      let dst ← dest.elim (freshSlot ty) pure
      emit t.toSite (["slice.table",dst,home] ++ rows)
      return some dst
  let operands ← stageOperands <| items.mapM fun (arg,fieldType) => do
    if let some src := movedField? ctx.path arg then return ← resolveOperand src
    if layout.positionResult arg then return ← evalField arg none
    let field ← freshSlot fieldType
    discard <| evalField arg (some field)
    retainField arg.site fieldType field
  let moves := items.any fun (arg,_) => (movedField? ctx.path arg).isSome
  let target := layout.destination? ty expected dest moves
  let result ← target.elim (freshSlot ty) pure
  let head := match tag with
    | none => ["pack",result]
    | some name => ["inject",result,SourceSlots.operandName name]
  emit t.toSite (head ++ operands)
  if layout matches .elements none _ then
    return some (← lendTemporary t.toSite ty result dest)
  let some dst := dest | return some result
  if result != dst then emit t.toSite ["move",result,dst]
  return some dst

end Vive.Surface.Frame.Expressions
