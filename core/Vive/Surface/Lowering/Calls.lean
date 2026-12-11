-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lowering.Layout
import Vive.Surface.Aggregate

namespace Vive.Surface.Lowering

private def put (site : Site) (dest : Array String) (src : Array String) : Emit Unit := do
  for (d,v) in dest.zip src do moveTo site d v

/-- Decode the physical result into its logical value. A split interface publishes
    only the output places initialized on the chosen edge. -/
def invoke (site : Site) (layout : ProcedureLayout) (actuals : Array String)
    (ty : Ty) (dest : Option (Array String) := none) (borrows : Array String := #[]) : Emit Value := do
  let close := do
    for child in borrows.reverse do emit site ["drop",child]
  let outputs ← match dest with
    | some actual => pure actual
    | none =>
      let carriers := Std.HashMap.ofList (layout.frame.formals.map (fun f => (f.name, f.type.getD "word")))
      layout.outputs.mapM fun n => localSlot ("?:" ++ carriers.get! n)
  let call := emitInvocation site layout.name (actuals.toList ++ outputs.toList)
  let env := (← read).types
  let kind := kindOf env ty
  if let some exits := layout.exits then
    let logical ← (Array.range (env.width ty)).mapM fun _ => slot
    let lanes := Std.HashMap.ofList (layout.outputs.zip outputs).toList
    let yes ← fresh; let no ← fresh; let join_ ← fresh
    call (.branch yes no)
    for e in exits do
      mark site (if e.success then yes else no)
      close
      put site logical (← Aggregate.fromExit ty e lanes).operands
      for name in e.payload do emit site ["clear",lanes.get! name]
      jump site join_
    mark site join_
    return Value.ofOperands logical kind
  if borrows.isEmpty then call (.otherwise (← refusal))
  else
    let yes ← fresh; let no ← fresh
    call (.branch yes no)
    mark site no
    close
    jump site (← refusal)
    mark site yes
    close
  if dest.isNone && kind.isWordValue then
    let values ← outputs.mapM fun output => do
      let home ← slot
      moveTo site home output
      emit site ["clear",output]
      return home
    return Value.ofOperands values kind
  return Value.ofOperands outputs kind

/-- A physical output can be forwarded only if the original caller keeps it
    vacant on refusal and no owned local requires cleanup. -/
def returnPlaces? (callee : Token) : Emit (Option (Array String)) := do
  let c ← read
  let some other := c.links[callee.text]? | return none
  if c.layout.exits.isSome || other.exits.isSome || !(← get).owners.isEmpty ||
      !(← get).hostCaptures.isEmpty then return none
  if c.layout.outputs.size != other.outputs.size then return none
  let retained := c.layout.frame.formals.any fun f => f.live && c.layout.outputs.contains f.name
  return if retained then none else some c.layout.outputs

/-- Materialize result slots only on the selected exit. In particular a split call
    can return a Source constructor through Core's refusal edge with a live payload. -/
def publish (site : Site) (v : Value) : Emit Unit := do
  let c ← read
  for (_,root) in ((← get).hostCaptures ++ c.hostOperands).reverse do emit site ["clear",root]
  if let some exits := c.layout.exits then
    return ← Aggregate.returnSplit site c.fn.get!.result v exits
  if let some n := v.literal then
    if let some label := (← get).returned[n]? then jump site label; return
    let label ← fresh
    mark site label; modify fun b => {b with returned := b.returned.insert n label}
  let outputs := c.layout.outputs
  let carrier := (c.fn.map fun f => coreKind c.types f.result).getD "word"
  for d in outputs, src in v.operands do moveTo site d src carrier
  emit site ["return","ok"]

/-- An immutable alias reuses the physical operand and its arithmetic facts.
    A mutable binding retains only the upper bound of its carrier. -/
def bindResult (name : Token) (v : Value) : Emit Unit := do
  let ctx ← read
  let mutableBinding := ctx.assigned.contains name.text
  let mutableHomes := (← get).mutableHomes
  let homeOf := fun operand => do
    if !mutableBinding && !mutableHomes.contains operand then return operand
    let home ← slot
    moveTo name.toSite home operand
    return home
  let ty := ctx.fn.bind fun f => f.bindings[name.toSite.key]?
  let home ← homeOf v.operand
  let tail ← v.tail.mapM homeOf
  let upper := if mutableBinding then (wordMask (ty.bind ctx.types.integerRep?)).toNat else v.upper
  bind name {name := home, tail, kind := v.kind, type := ty, upper}

end Vive.Surface.Lowering
