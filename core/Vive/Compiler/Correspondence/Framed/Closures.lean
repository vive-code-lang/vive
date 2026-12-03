-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ClosureAdapters

/-! Interpret a nested function in a lexical child context. Its body
    produces a named program and the set of referenced outer places.
    Store the body with the signature induced by those uses. The
    remaining statements see a direct callable or a nominal receiver. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Parse Token)
open Surface.Frame.Logical (Header)

private structure Binding where
  key : Token
  spec : Option String
  moveAll : Bool
  fn : Token
  params : Array Token

private def binding : Parse Binding := do
  Surface.expect "let"
  let t ← Surface.take
  let spec ← if ← Surface.accept ":" then some <$> Surface.Frame.parseWord ["="] else pure none
  Surface.expect "="
  let moveAll ← Surface.accept "move"
  let fn ← Surface.peek
  Surface.expect "fn"
  let mut params := #[]
  while (← Surface.peek).text != "<eof>" do params := params.push (← Surface.take)
  return ⟨{t with text := Surface.Frame.symbolText t}, spec, moveAll, fn, params⟩

private def lookupReceiver (ctx : Context) (site : Source.Line) (spec stem : String)
    (params : List String) : Core.Result Receiver := do
  let state : Surface.Frame.State := {
    cursor := {path := ctx.origin, tokens := #[]}
    calls := ctx.calls, signature := ctx.source.signature, file := site.file}
  let (env, _) ← Surface.Pass.finish (Surface.Frame.Closure.Environment.resolve site spec stem params) state
  return env

private def Binding.header (b : Binding) (ctx : Context) (site : Source.Line)
    (receiver : Option Receiver) (worker : String) : Core.Result Header := do
  if let some e := receiver then
    if b.params.isEmpty then return e.header site worker
  let t := b.fn.toSite.token
  let ts := #[t "private", b.fn, t worker] ++ b.params ++ #[t "<eof>"]
  let h ← Surface.Frame.Logical.parseTokens ctx.origin site.file ts (defaults := ctx.source.defaults)
  return {h with declaration := ctx.calls.nominals.declaration h.declaration}

private def child (ctx : Context) (h : Header) (r : Inherited) : Core.Result (Context × Environment) := do
  let some owner := ctx.source.body.logical | throw "expected a logical closure scope"
  let exits ← h.exits owner.arithmetic owner.qualifier
  let source := {ctx.source with declaration := h.declaration
                                 signature := h.declaration.procedure.get!.frame
                                 body := {ctx.source.body with logical := some exits}}
  let (ctx_, state) := initial source ctx.origin
  return ({ctx_ with calls := ctx.calls, localCalls := r.calls}, r.enter state)

def defineLocal (header : Phrase) (body : Read Unit) : Read Context := do
  let ctx ← read
  let b ← liftM (header.read (← syntaxContext) binding)
  let owner := ctx.source.declaration.procedure.get!.name
  let name ← liftM (Core.declaredProc owner)
  let stem := "_closure_" ++ Identifier.component name.name ++ "_" ++ toString (← get).helperCount
  let worker := stem ++ owner.drop name.name.length
  let target := Surface.Frame.Interface.applied stem name.params
  let site : Source.Line := ⟨b.key.line, .text [], ctx.source.declaration.header.file, b.key.column⟩
  let recv ← liftM (b.spec.mapM (lookupReceiver ctx site · stem name.params))
  let h ← liftM (b.header ctx site recv worker)
  let r := inherited (← get) ctx.localCalls h.declaration.procedure.get!.frame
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
  match recv with
  | none => registerLocal b.key target sig captures b.moveAll
  | some e => registerReceiver b.key target e captures b.moveAll path

end Vive.Compiler.Correspondence.Framed
