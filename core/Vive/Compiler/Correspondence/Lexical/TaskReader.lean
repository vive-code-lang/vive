-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Arms
import Vive.Surface.Concurrency.Scope

/-! A scope first snapshots every argument. It requests launches in
    source order, and runs the foreground after the last successful
    launch. One lexical binding per observation receives its complete
    result after the join. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Task

private structure Captured where
  name : Surface.Token
  extents : List String
  ty : Surface.Ty
  shape : Shape
  capture : Scalar
  work : Scalar

private def window (root : String) (lo hi : Scalar) : Scalar :=
  let size := Scalar.invoke (.access root .length) []
  let ok := Scalar.choose (.compare .atMost hi (.var .subject)) (.tuple [lo,hi]) .refuse
  .withVar .subject size (.choose (.compare .atMost lo hi) ok .refuse)

private def whole (fn : Surface.CheckedFunction) : Surface.Expr → Option String
  | .name t => do
    let .view .words ← fn.params.toList.lookup t.text | none
    return t.text
  | _ => none

private def snapshot (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (arg : Surface.Expr) :
    Result (Option Scalar × Option Loan) := do
  if let some n := whole fn arg then
    return (some (.tuple [.lit 0,.var (.extent n)]),some ⟨n,true⟩)
  let loan := requestLoan? fn arg
  if let some ref := loan then
    if let .window _ _ lo hi := arg then
      return (some (window ref.name (← Scalar.read types fn lo) (← Scalar.read types fn hi)),loan)
    return (none,loan)
  return (some (← Scalar.read types fn arg),none)

private def worker (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (job : Surface.Concurrency.Worker) :
    Result Captured := do
  let .call op args := job.call | throw "expected a named task"
  let some (.procedure n) := (fn.exprs[op.toSite.key]?).bind (·.call) | throw s!"unresolved task '{op.text}'"
  let inputs ← args.toList.mapM (snapshot types fn)
  let ty ← typeOf fn op.toSite
  let val ← Shape.read types ty
  let target := Request.procedure n (inputs.filterMap Prod.snd)
  return ⟨job.name,args.toList.filterMap (whole fn),ty,val,.tuple (inputs.filterMap Prod.fst),.invoke target [.var (.snapshot job.name.text)]⟩

private def fields (offset : Nat) : List Captured → Bindings
  | [] => []
  | x::xs => (x.name,⟨offset,x.shape⟩)::fields (offset+x.shape.width) xs

structure Plan where
  locals : Named Surface.Ty
  arm : Arm
  group : Scalar

def read (types : Surface.TypeEnv) (fn : Surface.CheckedFunction) (name : Surface.Token) (block : Array Surface.Stmt)
    (scopeKey : Surface.Token → String := (·.text)) : Result Plan := do
  let scope ← Surface.Concurrency.scope fn.path name block
  let children ← scope.children.toList.mapM (worker types fn)
  let next ← scope.foreground.toList.mapM (worker types fn)
  let workers := children ++ next
  let payload := Shape.fields (workers.map Captured.shape)
  let .result ok err := fn.result | throw "expected a Result from a task parent"
  let propagate : Propagation := ⟨payload,← Shape.read types ok,← Shape.read types err⟩
  let active := Scalar.tuple (.lit 0 :: next.map Captured.work)
  let launches := children.foldr (fun c rest => .queued (scopeKey name) c.name.text rest c.work) active
  let flow := workers.foldr (fun c tail => .withVar (.snapshot c.name.text) c.capture tail) (.propagate propagate launches)
  let names := (workers.flatMap Captured.extents).eraseDups
  let flow := names.foldr (fun n tail => .withVar (.extent n) (.invoke (.access n .length) []) tail) flow
  return ⟨workers.map (fun c => (c.name.text,c.ty)),{names := fields 0 workers},flow⟩

end Task

end Vive.Compiler.Correspondence.Lexical
