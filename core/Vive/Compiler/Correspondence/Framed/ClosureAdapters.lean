-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.ClosureScope

/-! A lexical call passes hidden places directly. A callable interface
    instead packs a nominal receiver. Its adapter lends fields to a
    reusable method. A consuming receiver is opened once, then restored
    or disposed according to each declared outcome. -/
namespace Vive.Compiler.Correspondence.Framed
open Surface (Site Token)
open Surface.Frame (Callable)
open Surface.Frame.Closure (Capture)

def registerLocal (local_ : Token) (name : String) (fn : Callable) (frame : Source.Signature) (caps : List Capture)
    (moveAll : Bool) : Read Context := do
  let args ← caps.mapM fun x => do
    if !moveAll && x.mode != .take then return (x.actual, x.mode)
    let dst ← temporary ((← typeOf x.actual).getD x.ty)
    effect local_.toSite "move" [x.actual, dst]
    return (dst, x.mode)
  if Surface.Frame.privateName local_.text then
    modify fun s => {s with scope := {s.scope with declared := s.scope.declared.insert local_.text}}
  let ctx ← read
  return {ctx with calls := ctx.calls.insertLocal local_ {fn with typeParams := []}
                   localCalls := ctx.localCalls.insert (Surface.Frame.localWorkerKey local_.text) ⟨name,args,Surface.Frame.Closure.signature frame caps none⟩}

private def release (captures : List Capture) (places : List String) : List Command :=
  (captures.zip places).filterMap fun (cap, x) =>
    if cap.mode == .take then none else some (.effect "drop" [x] .next)

private def complete (e : Receiver) (captures : List Capture) (places : List String)
    (target : String) (yes : Bool) : List Command :=
  let self := e.self.name
  let exit_ := if yes then e.call.frame.ok else e.call.frame.err
  let restore := if e.retains exit_ then [Command.effect "pack" (self :: places) .next] else release captures places
  .label target :: restore ++ [.finish yes]

def adapter (e : Receiver) (site : Site) (target : String) (captures : List Capture) : Program := Id.run do
  let e := e.forAdapter.1
  let self := e.self
  let signature := {e.call.frame with member := none}
  let args := (signature.formals.map (·.name)).filter (· != self.name)
  let call := fun fields edge => Command.effect "call" (target :: args ++ fields) edge
  let (locals, code) := if e.call.mode self == .take then
    let locals := captures.zipIdx.map fun (c, i) => (s!"(slot {i})", c.ty)
    let ps := locals.map Prod.fst
    let yes := "(accepted)"
    let no := "(declined)"
    (locals, [Command.effect "unpack" (self.name :: ps) .next, call ps (.branch yes no)] ++
      complete e captures ps yes true ++ complete e captures ps no false)
  else
    let ps := captures.map fun x => self.name ++ "." ++ x.name
    ([], [call ps .propagate, Command.finish true])
  return {origin := .adapter e, locals := locals.toArray
          commands := (code.map (site, ·)).toArray}

def registerReceiver (local_ : Token) (name : String) (e : Receiver) (caps : List Capture)
    (moveAll projected : Bool) (path : List Nat) : Read Context := do
  let fields ← caps.mapM fun x => do
    if moveAll || x.mode != .read then return x.actual
    let tmp ← temporary x.ty
    effect local_.toSite "dup" [tmp, x.actual]
    return tmp
  let stored := Surface.Frame.Closure.receiverFields caps
  let header := e.declaration stored
  let key := e.call.memberKey e.constructor
  let methods := [(e.call.frame.member.get!.name,e.method)]
  let ctx ← read
  let env := ctx.source.environment
  let env := {env with shapes := env.shapes.add header}
  let associated := ctx.calls.associated.insert key ⟨e.arguments.tail!,e.params,true⟩ methods
  let dst ← introduce local_.text e.receiver
  effect local_.toSite "pack" (dst :: fields)
  if projected then
    modify fun s => {s with helperCount := s.helperCount + 2}
  else
    let worker := Surface.Frame.Interface.applied (e.constructor ++ "_call") e.params
    let plan := {adapter e local_.toSite name stored with scopePath := path}
    modify fun s => {s with workers := s.workers.push (worker, plan), helperCount := s.helperCount + 3}
  return {ctx with source := {ctx.source with environment := env}, calls := {ctx.calls with associated}}

end Vive.Compiler.Correspondence.Framed
