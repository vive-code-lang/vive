-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Windows
import Vive.Surface.Frame.OperationSyntax

namespace Vive.Compiler.Correspondence.Framed
open Surface (Site)
open Surface.Frame (Callable)
open Core.Check (Continuation)

def routed (site : Site) (suffix : Suffix) (act : Continuation → Read Unit) : Read Unit := do
  match suffix with
  | .edge route => act route
  | .either =>
    let join ← label
    act (.target join)
    mark site join
  | .retry =>
    let some target := (← get).scope.retry | throw "retry outside a retry block"
    act (.otherwise (← target.route))

private def needsPlace (key : String) : Read Bool := do
  unless Surface.Frame.simpleDestination key do return false
  unless (← get).hasPlace key do return true
  return (← nameType key).isNone

private def inferOutput (key ty : String) (site : Option Site := none) : Read String := do
  unless (← get).scope.inner do return ← introduce key ty
  let before := (← get).program.locals.size
  let place ← if (← read).shared.get.contains key then ensure key ty else introduce key ty
  if let some s := site then
    if (← get).program.locals.size != before then beginResult s place ty
  return place

/-- A vacant position has the type selected for the formal. For a
    returned record with a loan, its anchor names the actual root. -/
def freshResults (site : Site) (callee : Callable) (args : List String) (store : Option String := none) : Read Unit := do
  let skip := if store.isSome then 1 else 0
  let c ← read
  if callee.frame.entry.length != callee.frame.formals.length then return
  let formals := callee.frame.formals.drop skip
  let mut evidence := c.calls.residentEvidence callee (← store.mapM nameType).join
  for (f, key) in formals.zip args do
    if let some ty := (← nameType key) <|> c.source.defaults.named[key]? then
      evidence := evidence.push (f, ty)
  let callee := (c.calls.inferStorage callee evidence).toOption.getD callee
  let named := (formals.map (·.name)).zip args
  for (f, key) in (callee.frame.formals.drop skip).zip args do
    if !f.live && key != "_" && (← needsPlace key) then
      let spelling := (f.type <|> callee.frame.resultType f.name).getD "word"
      let names := (← get).scope.names
      let place := c.calls.resultPlace spelling (fun n => names.argument ((named.lookup n).getD n))
      discard <| inferOutput key place.ty (some site)

abbrev Written (op : Operation) := {r : Windows.Rows // op.windows? = some r.written}

structure Actuals (op : Operation) where
  signature : Option Callable
  supplied : List String
  places : List String
  windows? : Option (Written op)

def Operation.supplied (op : Operation) (logical : Bool) (formals : List String) : Read (List String × Option (Written op)) := do
  if logical then
    match h : op.windows? with
    | some xs =>
      let rows ← Windows.arguments xs formals
      return (rows.val.actual.map Windows.Row.text, some ⟨rows.val,by rw [rows.property.1]; exact h⟩)
    | none => pure ()
  return (← liftM (forwarded op.operands formals id),none)

def actuals (site : Site) (op : Operation) (target : String) : Read (Actuals op) := do
  let c ← read
  let signature ← liftM (c.calls.lookup target)
  let formals := signature.elim [] (·.frame.formals)
  let (args,windows) ← op.supplied c.source.body.logical.isSome (formals.map (·.name))
  if c.source.body.logical.isSome then
    if let some callee := signature then
      let values ← callee.widenInputs c.source.environment.shapes args nameType fun x ty d => do
        promoteInteger site (← name x) ty d
      freshResults site callee args
      return ⟨signature,args,values.map (← get).scope.names.argument,windows⟩
  return ⟨signature, args, args.map (← get).scope.names.argument,windows⟩

def issueFrame (callee : Callee) (site : Surface.Site) (given : List Input) (edge : Core.Check.Continuation)
    (outputs? : Option Bindings := none) (positional := false) : Read Unit := do
  let dispatch? ← if positional then some <$> label else pure none
  let args ← callee.evaluate given (dispatch? := dispatch?)
  let row := args.val.inputs.map fun x => (x.formal,x.bounds?.getD x.actual)
  let frame ← match outputs? with
    | none => CallFrame.prepare site callee.signature args.val.row none none []
    | some outputs => do
      let frame := CallFrame.mk callee.signature row outputs none
      if !outputs.isEmpty then freshResults site callee.signature frame.row
      let vacant ← outputs.mapM fun (key,place) => do return (key,← name place)
      pure {frame with vacant}
  if let some at_ := dispatch? then mark site at_
  let first ← checkpoint site
  let edge ← args.val.testedEdge edge
  effect site "call" (callee.target.text :: {frame with inputs:=row}.row) edge
  let last ← checkpoint site
  let direct (fs : List Source.Formal) (position : String) :=
    let actions := fs.filterMap fun f =>
      (frame.vacant.lookup f.name).map fun place => Issue.send ⟨f.name,place,place⟩
    CallOutputs.mk actions position position
  let (accepted,refused?) := match edge with
    | .branch yes no => (yes,some no)
    | _ => (last,none)
  let results := direct callee.signature.successResults accepted
  let failure? := refused?.map (direct callee.signature.failureResults)
  let ctx ← read
  let plan := InvocationPlan.mk callee.written (callee.symbol ctx) (callee.workerSignature ctx callee.signature.frame)
    args.val results failure? first last
  modify fun s => {s with program := {s.program with calls := s.program.calls.push plan}}

def Callee.inputAt (c : Callee) (site : Site) (f : Source.Formal) (arg : Surface.Frame.CallOperand)
    (parent? : Option Surface.Expr := none) :=
  let base := fun n => parent?.getD (.name (site.token n))
  let expr : Surface.Expr := match arg with
    | .place n => base n
    | .window n i count => .window (base n) site i count
    | .resident e => e
  let marker := (c.signature.mode f).argument
  let loan := match expr with | .unary op _ => op.text == "&" | _ => false
  let marked := if marker.isEmpty || loan then expr else .unary (site.token marker) expr
  (term marked).toInput

/-- The receiving signature assigns a mode to each live frame position.
    Projected windows go directly to the callee. Vacant positions
    already name their final destinations on the caller's success edge. -/
private def issueResident (site : Site) (op : Operation) (args : List Surface.Frame.CallOperand)
    (edge : Continuation) : Read Unit := do
  let some c ← callee? (site.token op.target) | throw "missing indexed signature"
  unless c.receiver.isNone && (op.policy matches .invoke) do throw "expected an ordinary call"
  let fs := c.signature.frame.formals
  let xs ← liftM (forwarded args (fs.map fun f => .place f.name) Windows.key)
  unless fs.length == xs.length do throw "indexed call arity"
  let mut inputs := #[]
  let mut places := []
  for (f,arg) in fs.zip xs do
    if let .place key := arg then places := (f.name,key) :: places
    if !f.live then continue
    inputs := inputs.push (c.inputAt site f arg)
  let dest ← c.signature.successResults.mapM fun f => do
    let some key := places.lookup f.name | throw "expected a result place"
    let existing ← name key
    if (← typeOf existing).isSome then return Destination.place existing
    return Destination.binding key false
  if ← inputs.toList.anyM residentOperand then
    discard <| c.resident inputs.toList (some dest) none (some edge)
  else
    let outputs ← (fs.filter (!·.live)).mapM fun f => do
      let some key := places.lookup f.name | throw "expected a result place"
      return (f.name,key)
    issueFrame c site inputs.toList edge (some outputs) true

def Operation.invoke (site : Site) (op : Operation) (target : String) (edge : Continuation) : Read Unit := do
  let args ← actuals site op target
  let kind ← liftM (op.policy.opcode args.supplied)
  let command := effect site kind (target :: args.places) edge
  let some rows := args.windows? | return ← command
  let names := (← get).scope.names
  let first ← checkpoint site
  command
  let last ← checkpoint site
  let plan := Windows.Plan.mk op target names rows.val rows.property first last
  modify fun s => {s with program := {s.program with windows := s.program.windows.push plan}}

private def parts (op : String) (args : List String) : Read (List String) := do
  if op == "tabulate" then return args.map (← read).source.environment.codes.extent
  if let some (shape,dsts,src) := Vive.Surface.Frame.ResultShape.operands? op args then
    let c ← read
    if c.source.body.logical.isSome then
      if let some types := shape.types? c.calls c.source.environment.shapes (← nameType src) then
        for (dst,ty) in dsts.zip types do
          if (← needsPlace dst) then
            discard <| inferOutput dst (c.source.defaults.named.getD dst ty)
    return args
  if op != "pack" && op != "unpack" then return args
  let root :: actual := args | return args
  let some ty ← nameType root | return args
  let source := (← read).source
  let some fields := (source.environment.shapes.fields ty).toOption | return args
  let expanded ← liftM (forwarded actual (fields.map Prod.fst) id)
  if op == "unpack" && source.body.logical.isSome then
    for (n, (_, field)) in expanded.zip fields do
      if (← needsPlace n) then discard <| inferOutput n field
  return root :: expanded

/-- A name in a procedure-operand position denotes a target. Declared
    field, tag and layout selectors retain their written spelling. -/
def arguments (ctx : Context) (env : Names) (op : String) (args : List String) :=
  let args := if (Source.LayoutQuery.fromOp? op).isSome then ctx.calls.nominals.layoutOperands args else args
  let callees := Source.Targets.indices (op :: args)
  args.zipIdx.map fun (n, i) =>
    if callees.contains (i+1) then resolveTarget ctx n
    else if Source.selector op (i+1) then n
    else env.argument n

def Operation.invokes (op : Operation) := !(op.policy matches .primitive)

private def editorArgs (c : Context) (site : Site) (target store : String) (written : List String) :
    Read (EditCall.Extra written) := do
  let signature ← if c.source.body.logical.isSome || written.contains ".." then liftM (c.calls.lookup target) else pure none
  if signature.isNone && written.contains ".." then throw s!"unknown signature for {target}"
  let fields := signature.elim [] (fun t => (t.frame.formals.drop 1).map (·.name))
  match h : forwarded written fields id with
  | .error why => throw why
  | .ok actual =>
    if c.source.body.logical.isSome then
      if let some callee := signature then freshResults site callee actual (some store)
    return ⟨fields,actual,forwarded_iff.mp h⟩

private def callbackPlan (c : Context) (more : String → String → (xs : List String) → Read (EditCall.Extra xs)) (site : Site) (op : Operation) :
    Read {p : EditCall.Plan // p.site = site ∧ p.op = op ∧ p.target = resolveTarget c p.handler} := do
  match h : op.operands with
  | handler :: store :: index :: state =>
    let target := resolveTarget c handler
    let args ← more target store state
    let names := (← get).scope.names
    let key ← checkpoint site
    return ⟨⟨site,op,handler,target,store,index,state,h,args,names,key,none⟩,rfl,rfl,rfl⟩
  | _ => throw "missing resident edit arguments"

def Operation.issueEditor (c : Context) (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  let plan ← callbackPlan c (editorArgs c site) site op
  effect site "edit.call" plan.val.request edge
  modify fun s => {s with program := {s.program with editors := s.program.editors.push plan.val}}

private def pairArgs (_ _ : String) (xs : List String) : Read (EditCall.Extra xs) :=
  if h : ∀ x ∈ xs, x ≠ ".." then pure ⟨[],xs,.explicit h⟩ else throw "missing pair argument"

def Operation.issuePair (splitAt : Bool) (c : Context) (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  let plan ← callbackPlan c pairArgs site op
  effect site (PairCall.form splitAt) plan.val.request edge
  let pair := PairCall.Plan.mk plan.val splitAt
  modify fun s => {s with program := {s.program with pairs := s.program.pairs.push pair}}

def Operation.issueRepeat (site : Site) (names : Names) (op : Operation) (edge : Continuation) : Read Unit := do
  match args : op.operands with
  | [dst,n,seed] =>
    let start ← checkpoint site
    let plan := Repeat.Plan.mk site op names dst n seed args start
    effect site "buffer.repeat" plan.operands edge
    modify fun s => {s with program := {s.program with repeats := s.program.repeats.push plan}}
  | _ => throw "expected destination, count and seed for buffer.repeat"

def Operation.performIn (c : Context) (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  let target := resolveTarget c op.target
  let logical := c.source.body.logical.isSome
  if op.invokes then
    if logical && op.windows?.isNone then
      if let some args := op.selections? then return ← issueResident site op args edge
    return ← op.invoke site target edge
  if target = "edit.call" then return ← op.issueEditor c site edge
  if target = "buffer.repeat" then return ← op.issueRepeat site (← get).scope.names edge
  if target = "split.call" then return ← op.issuePair true c site edge
  if target = "ranges.call" then return ← op.issuePair false c site edge
  if logical then
    for dst in op.operands.take (Surface.Frame.wordResults target) do
      if Surface.Frame.simpleDestination dst then discard <| ensure dst "word"
  let xs ← parts target op.operands
  let args := arguments c (← get).scope.names target xs
  if logical && ["clear", "drop"].contains target && args.length > 1 then
    for arg in args do effect site target [arg]
  else effect site target args edge

def perform (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  op.performIn (← read) site edge

end Vive.Compiler.Correspondence.Framed
