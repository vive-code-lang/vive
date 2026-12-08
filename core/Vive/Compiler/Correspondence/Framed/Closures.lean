-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ClosureAdapters
import Vive.Compiler.Correspondence.Framed.Primitives

/-! Interpret a nested function in a lexical child context. Its body
    produces a named program and the set of referenced outer places.
    Store the body with the signature induced by those uses. The
    remaining statements see a direct callable or a nominal receiver. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Parse Token)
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
  let exits := exits.inheritInputs owner
  let source := {ctx.source with declaration := h.declaration
                                 signature := h.declaration.procedure.get!.frame
                                 body := {ctx.source.body with logical := some exits}}
  let (ctx_, state) := initial source ctx.origin
  return ({ctx_ with calls := ctx.calls, localCalls := r.calls}, r.enter state)

def defineLocal (header : Phrase) (body : Read Unit) : Read Context := do
  let ctx ← read
  let b ← liftM (header.read (← syntaxContext) Surface.Frame.Closure.binding)
  let owner := ctx.source.declaration.procedure.get!.name
  let name ← liftM (Core.declaredProc owner)
  let ⟨stem,worker,target⟩ := ctx.workerName .closure (toString (← get).helperCount)
  let site : Source.Line := ⟨b.key.line, .text [], ctx.source.declaration.header.file, b.key.column⟩
  let recv ← liftM (b.spec.mapM (lookupReceiver ctx site · stem name.params))
  let ty? := (← b.selection?.mapM (fun e => nameType e.store)).join
  let h ← liftM (b.header ctx.origin site ctx.calls ctx.source.defaults ty? recv worker)
  let scope := (← get).scope
  let storage := b.selection?.elim [] (fun sel => (scope.names.place sel.store).splitOn ".")
  let r := inherited (← get) ctx h.declaration.procedure.get!.frame storage
  let (inner, start) ← liftM (child ctx h r)
  let parent ← get
  let path := parent.program.scopePath ++ [parent.nextChild]
  let start := {start with program := {scopePath := path}}
  let (_, done_) ← liftM (((body *> endBody b.key.toSite).run inner).run start)
  let capture := r.plan done_.uses
  let captures := capture.selected
  let (_, sig) ← liftM (Surface.Frame.Callable.ofProcedure h.declaration.header h.declaration.procedure.get!)
  let plan := {done_.program with origin := .lifted sig.frame capture recv}
  modify fun s => {s with workers := s.workers.push (worker, plan) ++ done_.workers
                          nextChild := s.nextChild + 1
                          helperCount := s.helperCount + 1 + done_.helperCount}
  if let some sel := b.selection? then
    let names := (sig.frame.formals.drop 1).map (·.name)
    let mut index ← coordinateInput sel.index
    if captures.any (fun cap => cap.actual == index && cap.mode != .read) then
      let saved ← temporary "word"
      effect sel.index.site "set" [saved,index]
      index := saved
    freshResults b.key.toSite sig names (some sel.store)
    request (← Framed.name sel.store) .edit
    for cap in captures do request cap.actual cap.mode
    let args := target :: sel.store :: index :: names ++ captures.map (·.actual)
    perform b.key.toSite ⟨.infer,"edit.call",args,none⟩ (sel.failure?.elim .propagate .otherwise)
    return ctx
  match recv with
  | none => registerLocal b.key target sig captures b.moveAll
  | some e => registerReceiver b.key target e captures b.moveAll path

end Vive.Compiler.Correspondence.Framed
