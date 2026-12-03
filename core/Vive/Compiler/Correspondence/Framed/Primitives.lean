-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Windows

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
    act (.otherwise target)

/-- A vacant position has the type selected for the formal. For a
    returned record with a loan, its anchor names the actual root. -/
private def freshResults (callee : Callable) (args : List String) : Read Unit := do
  let c ← read
  let formals := callee.frame.formals
  if callee.frame.entry.length != formals.length then return
  let mut evidence := #[]
  for (f, key) in formals.zip args do
    if let some ty := (← typeOf key) <|> c.source.defaults.named[key]? then
      evidence := evidence.push (f, ty)
  let callee := (c.calls.inferStorage callee evidence).toOption.getD callee
  let named := (formals.map (·.name)).zip args
  for (f, key) in callee.frame.formals.zip args do
    if !f.live && key != "_" && Identifier.valid key && (← typeOf key).isNone then
      let spelling := (f.type <|> callee.frame.resultType f.name).getD "word"
      let names := (← get).scope.names
      let ty := Surface.Frame.callPlaceType spelling (fun n => names.argument ((named.lookup n).getD n))
      discard <| inferOutput key ty

def policyName (p : Policy) (args : List String) : Core.Result String := do
  match p with
  | .permit items => return Core.Effects.callSpelling (← items.mapM (Surface.Frame.permitActual args))
  | .isolated => return "call.isolated"
  | _ => return "call"

structure Actuals where
  signature : Option Callable
  supplied : List String
  places : List String

def actuals (op : Operation) (target : String) : Read Actuals := do
  let c ← read
  let signature ← liftM (c.calls.lookup target)
  let formals := signature.elim [] (·.frame.formals)
  let written ← match c.source.body.logical, op.windows? with
    | some _, some xs => Windows.arguments xs
    | _, _ => pure op.operands
  let args ← liftM (forwarded written (formals.map (·.name)) id)
  if c.source.body.logical.isSome then
    if let some callee := signature then freshResults callee args
  return ⟨signature, args, args.map (← get).scope.names.argument⟩

private def invoke (site : Site) (op : Operation) (target : String) (edge : Continuation) : Read Unit := do
  let args ← actuals op target
  let kind ← liftM (policyName op.policy args.supplied)
  effect site kind (target :: args.places) edge

private def parts (op : String) (args : List String) : Read (List String) := do
  if op != "pack" && op != "unpack" then return args
  let root :: actual := args | return args
  let some ty ← typeOf root | return args
  let source := (← read).source
  let some fields := (source.environment.shapes.fields ty).toOption | return args
  let expanded ← liftM (forwarded actual (fields.map Prod.fst) id)
  if op == "unpack" && source.body.logical.isSome then
    for (n, (_, field)) in expanded.zip fields do
      if Identifier.valid n && (← typeOf n).isNone then discard <| inferOutput n field
  return root :: expanded

/-- A name in a procedure-operand position denotes a target. Declared
    field, tag and layout selectors retain their written spelling. -/
def arguments (ctx : Context) (env : Names) (op : String) (args : List String) :=
  let callees := Source.Targets.indices (op :: args)
  args.zipIdx.map fun (n, i) =>
    if callees.contains (i+1) then resolveTarget ctx n
    else if Source.selector op (i+1) then n
    else env.argument n

def perform (site : Site) (op : Operation) (edge : Continuation) : Read Unit := do
  let c ← read
  let target := resolveTarget c op.target
  let logical := c.source.body.logical.isSome
  let call := !(op.policy matches .infer) || (logical && c.calls.contains (Source.Targets.name target))
  if call then return ← invoke site op target edge
  if logical then
    for dst in op.operands.take (Surface.Frame.wordResults target) do
      if Identifier.valid dst then discard <| ensure dst "word"
  let xs ← parts target op.operands
  let args := arguments c (← get).scope.names target xs
  if logical && ["clear", "drop"].contains target && args.length > 1 then
    for arg in args do effect site target [arg]
  else effect site target args edge

end Vive.Compiler.Correspondence.Framed
