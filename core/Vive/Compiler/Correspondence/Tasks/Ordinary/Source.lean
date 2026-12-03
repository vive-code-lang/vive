-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Ordinary.Inputs
import Vive.Compiler.Correspondence.Tasks.Prefix.Source

namespace Vive.Compiler.Correspondence.Tasks.Ordinary
open Core Reference

open Prefix (Cell Values Test Term Homes)
open Surface.Concurrency (functionDecl checkedStatements sourceTarget)

structure Plan where
  name : String
  formals : List String
  inputs : List Cell
  outputs : List String
  tests : List Test
  child : Worker
  rest : List Worker
  fore : Option Worker

def Plan.children (plan : Plan) := plan.child :: plan.rest

def Plan.slots (plan : Plan) := List.range' plan.inputs.length plan.outputs.length

def Plan.frame (plan : Plan) : Homes := ((plan.inputs.map some) ++ List.replicate plan.outputs.length none).toArray

def Plan.fits (plan : Plan) (v : Values) := plan.tests.all (Test.holds v)

private def argument (c : Expression.Source) (bindings : Array Cell) : Surface.Expr → Result Cell
  | .name t => do
    let i ← Prefix.formal c t
    let some x := bindings[i]? | throw s!"missing capture '{t.text}'"
    return x
  | .literal _ n =>
    if n < UInt64.size then .ok (.value (.literal n.toUInt64)) else .error "expected a word literal"
  | .boolean _ b => .ok (.value (.literal (if b then 1 else 0)))
  | _ => .error "expected an incoming task argument"

private def role (c : Expression.Source) (bindings : Array Cell) (worker : Surface.Concurrency.Worker) : Result Worker := do
  let target ← sourceTarget c.fn worker.call
  let some layout := c.layouts[target]? | throw s!"missing worker '{target}'"
  let some name := c.resolve layout.name | throw s!"missing selected worker '{layout.name}'"
  let .call _ args := worker.call | throw "expected a direct worker call"
  unless layout.inputs.size == args.size && layout.inputs.all (fun xs => xs.size == 1) do
    throw "expected one input cell per formal"
  return ⟨name,←args.toList.mapM (argument c bindings),layout.inputs.flatten.toList,layout.outputs.toList⟩

/-- Recover incoming parameter references and literal captures
    from the lexical call map before examining the selected code. -/
def request (c : Expression.Source) : Result Plan := do
  unless c.adapter?.isNone do throw "expected an authored scope parent"
  let some body := checkedStatements c.fn | throw "missing checked statement body"
  let [.taskScope group statements] := body.toList | throw "expected a direct task scope"
  let scope ← Surface.Concurrency.scope c.fn.path group statements
  let some layout := c.layouts[c.fn.decl.name.text]? | throw "missing parent layout"
  let some name := c.resolve layout.name | throw "missing selected parent"
  let n := c.fn.params.size
  unless layout.inputs.size == n && layout.inputs.all (fun slots => slots.size == 1) &&
      n == (functionDecl c.fn).params.size do throw "expected one input slot per formal"
  let mut inputs := #[]
  let mut tests := []
  for i in [:n] do
    let ty := c.fn.params[i]!.2
    if ty == .view .bytes then inputs := inputs.push (.reader i)
    else
      inputs := inputs.push (.value (.input i))
      let domain ← if ty == .named "Bool" then pure (Prefix.bounds (.input i) 0 1) else Prefix.domain c (.input i) ty
      tests := tests ++ domain
  let child :: rest ← scope.children.toList.mapM (role c inputs) | throw "missing launched worker"
  let fore ← scope.foreground.mapM (role c inputs)
  return ⟨name,layout.inputs.flatten.toList,inputs.toList,layout.outputs.toList,tests,child,rest,fore⟩

end Vive.Compiler.Correspondence.Tasks.Ordinary
