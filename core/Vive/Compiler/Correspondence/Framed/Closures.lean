-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ClosureAdapters
import Vive.Compiler.Correspondence.Framed.Primitives

/-! Interpret a nested function in a lexical child context. Its body
    produces a named program and the set of referenced outer places.
    Store the body with the signature induced by those uses. The
    remaining statements see a direct callable or a nominal receiver. -/
namespace Vive.Compiler.Correspondence.Framed
open Core.Check (Continuation)
open Surface (Parse Token Site)
open Surface.Frame.Logical (Header)

private def lookupReceiver (ctx : Context) (site : Source.Line) (spec stem : String)
    (params : List String) : Core.Result Receiver := do
  let state : Surface.Frame.State := {
    cursor := {path := ctx.origin, tokens := #[]}
    calls := ctx.calls, signature := ctx.source.signature, file := site.file}
  let (env, _) ← Surface.Pass.finish (Surface.Frame.Closure.Environment.resolve site spec stem params) state
  return env

private def child (ctx : Context) (h : Header) (r : Inherited) : Core.Result (Context × Environment) := do
  let some owner := ctx.source.body.logical | throw "expected a logical closure scope"
  let exits ← h.exits owner.arithmetic owner.qualifier
  let source := {ctx.source with declaration := h.declaration
                                 signature := h.declaration.procedure.get!.frame
                                 body := {ctx.source.body with logical := some exits}}
  let (ctx_, state) := initial source ctx.origin
  return ({ctx_ with calls := ctx.calls, localCalls := r.calls}, r.enter state)

private def endLocal (site : Site) (resume? : Option String) : Read Surface.Frame.Closure.Forward := do
  let returned := resume?.isSome && (← get).program.commands.any fun (_,c) =>
    c matches .finish true | .effect "tail" ..
  let continues ← if returned then fallsThrough else pure false
  if continues then
    closeTo 0
    effect site "set" [resume?.get!,"1"]
    append site (.finish false)
  endBody site
  return ⟨returned,continues⟩

private def callerReturn (site : Site) (results : List Source.Formal) : Read Unit := do
  let owner := (← read).source.body.logical.get!
  for (r,dst) in results.zip owner.success do
    let src ← Framed.name r.name
    if r.type == some "word" then effect site "set" [dst,src]
    else effect site "move" [src,dst]
  finish site true

def defineLocal (header : Phrase) (body : Read Unit) : Read Context := do
  let ctx ← read
  let b ← liftM (header.read (← syntaxContext) Surface.Frame.Closure.binding)
  let owner := ctx.source.declaration.procedure.get!.name
  let name ← liftM (Core.declaredProc owner)
  let ⟨stem,worker,target⟩ := ctx.workerName .closure (toString (← get).helperCount)
  let site : Source.Line := ⟨b.key.line, .text [], ctx.source.declaration.header.file, b.key.column⟩
  let recv ← liftM (b.spec.mapM (lookupReceiver ctx site · stem name.params))
  let ty? := (← b.selection?.mapM (fun e => nameType e.store)).join
  let h ← liftM (b.header ctx.origin site ctx.calls ctx.source.defaults ctx.source.body.logical.get! ty? recv worker)
  let scope := (← get).scope
  let storage := b.selection?.elim [] (fun sel => (scope.names.place sel.store).splitOn ".")
  let outer := b.selection?.any (·.forwards)
  let results := if outer then Surface.Frame.Closure.forwardedResults stem ctx.source.signature ctx.source.body.logical.get! else []
  let declared := if outer then Surface.Frame.Closure.returning h results ctx.source.body.logical.get!.resultDefaults else h
  let resume := stem ++ "_resume"
  let r := inherited (← get) ctx declared storage
  let (inner, start) ← liftM (child ctx declared r)
  let parent ← get
  let path := parent.program.scopePath ++ [parent.nextChild]
  let start := {start with program := {scopePath := path}}
  let final := endLocal b.key.toSite (if outer then some resume else none)
  let (forward,done_) ← liftM (((body *> final).run inner).run start)
  let h := if forward.exits then declared else h
  let mut capture := r.plan done_.uses
  let mut flag? := none
  if forward.continues then
    let flag ← temporary "word"
    effect b.key.toSite "set" [flag,"0"]
    let use := {capture.uses with modes := capture.uses.modes.insert resume .edit}
    capture := {available := capture.available ++ [⟨resume,flag,"word",.edit⟩],uses := use}
    flag? := some flag
  let captures := capture.selected
  let (_, sig) ← liftM (Surface.Frame.Callable.ofProcedure h.declaration.header h.declaration.procedure.get!)
  let plan := {done_.program with origin := .lifted sig.frame capture recv}
  modify fun s => {s with workers := s.workers.push (worker, plan) ++ done_.workers
                          nextChild := s.nextChild + 1
                          helperCount := s.helperCount + 1 + done_.helperCount}
  if let some sel := b.selection? then
    let names := (sig.frame.formals.drop 1).map (·.name)
    let mut index ← coordinateInput sel.index
    if sel.regionType?.isSome || captures.any (fun cap => cap.actual == index && cap.mode != .read) then
      let saved ← temporary "word"
      effect sel.index.site "set" [saved,index]
      index := saved
    freshResults b.key.toSite sig names (some sel.store)
    let (op,args) ← if sel.regionType?.isSome then do
        let ⟨_,driver,call⟩ := ctx.workerName .closure (toString parent.helperCount ++ "_at")
        let lifted := Surface.Frame.Closure.signature sig.frame captures recv
        let declaration := Surface.Frame.Closure.atAddress site driver target lifted
        let written := declaration.procedure.get!.frame
        let adapter : Program := {origin := .lifted written ⟨[],capture.uses⟩ none}
        modify fun s => {s with workers := s.workers.push (driver,adapter), helperCount := s.helperCount + 1}
        pure ("call",call :: index :: names)
      else do
        request (← Framed.name sel.store) .edit
        pure ("edit.call",target :: sel.store :: index :: names)
    for cap in captures do request cap.actual cap.mode
    let args := args ++ captures.map (·.actual)
    let edge := sel.failure?.elim Continuation.propagate .otherwise
    if let some flag := flag? then
      let yes ← label
      let no ← label
      perform b.key.toSite ⟨.primitive,op,args,none⟩ (.branch yes no)
      mark b.key.toSite yes
      callerReturn b.key.toSite results
      mark b.key.toSite no
      effect b.key.toSite "eq" [flag,"1"] edge
    else
      perform b.key.toSite ⟨.primitive,op,args,none⟩ edge
      if forward.exits then callerReturn b.key.toSite results
    return ctx
  match recv with
  | none => registerLocal b.key target sig captures b.moveAll
  | some e => registerReceiver b.key target e captures b.moveAll path

end Vive.Compiler.Correspondence.Framed
