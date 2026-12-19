-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ClosureAdapters
import Vive.Compiler.Correspondence.Framed.Primitives
import Vive.Compiler.Correspondence.Framed.Returns

/-! Interpret a nested function in a lexical child context. Its body
    produces a named program and the set of referenced outer places.
    Store the body with the signature induced by those uses. The
    remaining statements see a direct callable or a nominal receiver. -/
namespace Vive.Compiler.Correspondence.Framed
open Core.Check (Continuation)
open Surface (Parse Token Site)
open Surface.Frame.Logical (Header)

private def child (ctx : Context) (h : Header) (r : Inherited) : Context × Environment :=
  let owner := ctx.source.body.logical
  let exits := h.exits owner.arithmetic owner.qualifier
  let source := {ctx.source with declaration := h.declaration
                                 signature := h.declaration.procedure.get!.frame
                                 body := {ctx.source.body with logical := exits}}
  let aliases := SourceSlots.protectedNames.filter fun (n,_) =>
    r.outer.contains n || r.scope.declared.contains n && !r.scope.fieldNames.contains n
  let protect := !aliases.isEmpty
  let (ctx_, state) := initial (if protect then source.operandNames else source) ctx.origin
  let state := r.enter state
  let state := if protect then
    {state with types := Source.operandTypes state.types
                scope.names.bindings := state.scope.names.bindings.insertMany (aliases.filter fun a => !r.scope.fieldNames.contains a.1)}
  else state
  ({ctx_ with calls := r.targets, localCalls := r.calls}, state)

private def carried (r : Surface.Frame.EditResult) (p : Program) : Program :=
  let yielding := Command.effect "return" ([r.destination.name, "Yield"] ++ r.outputs.map (·.name) ++ r.kept "Yield") .next
  let commands := p.commands.map fun (site,c) => (site, match c with
    | .finish true => yielding
    | .effect "return" [dst,tag] edge =>
      if dst == r.destination.name then .effect "return" ([dst,tag] ++ r.kept tag) edge else c
    | _ => c)
  {p with commands}

private def routeResult (site : Site) (place : String) (r : Surface.Frame.EditResult) (actual : Source.Formal → String) : Read Unit := do
  let routes ← r.arms.mapM fun arm => do
    let ctx ← read
    let places ← match arm.exit with
      | .resume => r.outputs.mapM (fun f => name (actual f))
      | .leave ok true =>
        if (← get).editor?.isNone then
          let exits := ctx.source.body.logical
          pure (if ok then exits.success else exits.failure)
        else arm.types.mapM fun ty => temporary (ctx.calls.resultPlace ty).ty
      | .leave _ false => pure []
    return (arm, places, ← label)
  let cases := routes.map fun (arm,args,dst) =>
    arm.exit.tag :: args ++ arm.kept.map (·.actual) ++ ["->",dst]
  effect site "match" (Core.Syntax.Variants.matchArgs place cases)
  for (arm,args,dst) in routes do
    mark site dst
    if let .leave ok _ := arm.exit then
      if let some editor := (← get).editor? then leaveEdit site editor ok args
      else finish site ok

def defineLocal (header : Phrase) (expressionType : Read String) (body : Read Unit) : Read Context := do
  let ctx ← read
  let reader ← syntaxContext
  -- The new worker owns its group names and result lenders.
  -- An edit still selects its resident from the enclosing groups.
  let reader := if header[1]?.any (fun t => t.val.text matches ":" | ":=") then
    {reader with exits.inputGroups := {}} else reader
  let b ← liftM (header.read reader Surface.Frame.Closure.binding)
  let owner := ctx.source.declaration.procedure.get!.name
  let name ← liftM (Core.declaredProc owner)
  let ⟨stem,worker,target⟩ := ctx.workerName .closure (toString (← get).helperCount)
  let site : Source.Line := ⟨b.key.line, .text [], ctx.source.declaration.header.file, b.key.column⟩
  let recv ← liftM (b.spec.mapM (Surface.Frame.Closure.Environment.resolve ctx.calls site · stem name.params))
  let ty? ← b.selection?.bindM (fun e => nameType e.store)
  let (h,bindings) ← liftM (b.header ctx.origin site ctx.calls reader.typeName?
    ctx.source.defaults ctx.source.body.logical ty? recv worker)
  let scope := (← get).scope
  let storage := b.selection?.elim [] (fun sel => (scope.names.place sel.store).splitOn ".")
  let parent ← get
  let (h,bindings) := b.boundHeader h bindings ctx.calls ctx.writtenEntry parent.uses.outer parent.types site.file
    (!scope.names.bindings.isEmpty || !scope.fieldNames.isEmpty)
  let path := parent.program.scopePath ++ [parent.nextChild]
  let editor? := b.selection?.map fun _ =>
    Surface.Frame.EditTarget.nested stem parent.editor? ctx.source.signature ctx.source.body.logical
  let derive := fun (h : Header) (pass : Surface.Frame.CapturePass)
      (projection : Option (Receiver × List Surface.Frame.Closure.Capture)) => do
    let ctx := projection.elim ctx fun (env,xs) =>
      let shapes := ctx.source.environment.shapes.add (env.declaration (Surface.Frame.Closure.receiverFields xs))
      {ctx with source.environment.shapes := shapes}
    let (h,r) := inherited parent ctx b h storage bindings projection
    let h ← if h.needsResultType then do
        let (inner,start) := child ctx h r
        let (ty,_) ← liftM ((expressionType.run inner).run start)
        pure (h.withResultType ty)
      else pure h
    let (inner,start) := child ctx h r
    let (addresses,start) := match b.loanInputs? ctx.calls h r.outer start.types with
      | none => ([],start)
      | some (refs,modes) => (refs,{start with types := start.types.insertMany refs,uses.modes := modes})
    let start := {start with program := {scopePath := path},editor?,capturePass := pass,
                             blockValue? := editor?.map fun _ => .resident}
    let (_,done_) ← liftM (((body *> endBody b.key.toSite).run inner).run start)
    let plan := r.plan ctx done_.uses
    pure (h,done_,{plan with available := Surface.Frame.Closure.borrowedCaptures addresses plan.available})
  let pass := parent.capturePass.child (recv.any (·.shared))
  let (h,done_,capture) ← derive h pass none
  let captures := capture.selected
  let receiver? := recv.filter (·.projects ctx.source.environment.shapes captures)
  let pending := receiver?.isSome || done_.capturePass == .deferred
  if pending && parent.capturePass != .body then
    modify fun s => {s with capturePass := .deferred}
  let (h,done_,capture) ← if pending && parent.capturePass == .body then
      derive h .body (receiver?.map (·,captures))
    else pure (h,done_,capture)
  let proc := h.declaration.procedure.get!
  let (_,original) ← liftM (Surface.Frame.Callable.ofProcedure h.declaration.header proc)
  let result? := done_.editor?.bind fun e =>
    e.result? (Surface.Frame.Interface.applied (Surface.Frame.Closure.nominalName ctx.calls stem "choice") ctx.calls.parameters) proc.frame done_.types captures
      (done_.program.commands.any fun (_,c) => c matches .finish true)
  let (program,sig) ← match result? with
    | none => pure (done_.program,original)
    | some r => do
      modify fun s => {s with helperCount := s.helperCount+1}
      let (_,sig) ← liftM (Surface.Frame.Callable.ofProcedure h.declaration.header {proc with frame := r.frame proc.frame})
      pure (carried r done_.program,sig)
  let frame := done_.editor?.elim sig.frame (·.refusal sig.frame captures)
  let plan := {program with origin := .lifted frame capture recv}
  modify fun s => {s with workers := s.workers.push (worker, plan) ++ done_.workers
                          nextChild := s.nextChild + 1
                          helperCount := s.helperCount + 1 + done_.helperCount}
  if let some sel := b.selection? then
    let mut index ← coordinateInput sel.index
    if sel.regionType?.isSome || captures.any (fun cap => cap.actual == index && cap.mode != .read) ||
        ctx.calls.groupCoordinate ctx.writtenEntry parent.uses.outer [] index then
      index ← captureWord sel.index.site index
    let actual := Surface.Frame.Closure.editorPlace bindings.aliases
    let names := (original.frame.formals.drop 1).map actual
    discard <| freshResults b.key.toSite original.layout names (some (.edit,sel.store))
    let names ← match result? with
      | none => pure names
      | some r => do
        let carrier ← temporary (ctx.calls.resultPlace r.destination.type.get! scope.names.place).ty
        pure ((sig.frame.formals.drop 1).dropLast.map actual ++ [carrier])
    let (op,args) ← if sel.regionType?.isSome then do
        let ⟨_,driver,call⟩ := ctx.workerName .closure (toString parent.helperCount ++ "_at")
        let lifted := Surface.Frame.Closure.signature frame captures recv
        let declaration := Surface.Frame.Closure.atAddress site driver target lifted
        let written := declaration.procedure.get!.frame
        let adapter : Program := {origin := .lifted written ⟨[],capture.uses⟩ none}
        modify fun s => {s with workers := s.workers.push (driver,adapter), helperCount := s.helperCount + 1}
        pure ("call",call :: index :: names)
      else do
        request (← Framed.name sel.store) .edit
        pure ("edit.call",target :: sel.store :: index :: names)
    for cap in captures do
      request cap.actual cap.mode (done_.editor?.any fun e => !e.localMoves.contains cap.name)
    let args := args ++ captures.map (·.actual)
    let edge := sel.failure?.elim Continuation.propagate .otherwise
    perform b.key.toSite ⟨.primitive,{b.key with text := op},args,none,none,none,[]⟩ edge
    if let some r := result? then routeResult b.key.toSite names.getLast! r actual
    return ctx
  match recv with
  | none => registerLocal b.key target (Surface.Frame.Closure.writtenLabels h sig captures) frame captures b.moveAll
  | some e => registerReceiver b.key target e captures b.moveAll receiver?.isSome path

end Vive.Compiler.Correspondence.Framed
