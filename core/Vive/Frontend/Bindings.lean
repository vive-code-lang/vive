-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Inputs
import Vive.Frontend.Header

/-! Resolve a physical method binding under its implementation's
    type parameters, retaining the declaring module and location. -/
namespace Vive.Frontend
open Vive.Core
open Header (Resolve)

def bindingArguments (args : List String) : Result (List String × Nat) := do
  if args.contains "_" then
    let receiver :: rest := args | throw "a receiver binding needs a nominal policy"
    unless receiver != "_" && !rest.isEmpty && rest.all (· == "_") do
      throw "a receiver binding needs a concrete policy followed by open type arguments"
    return ([receiver], rest.length)
  return (args, 0)

def readBinding (resolve : Resolve) (origin : String) (line : BindingHeader) : Result MethodBinding := problemAt line.location do
  let ["bind", spec, target] := line.toLine.words | throw "expected 'bind method<T,...> implementation'"
  let (method, args) ← nameArg spec
  let (concrete, openArity) ← bindingArguments args
  let (target,params) ← declaredName target
  return {method, types := ← concrete.mapM (resolve params), openArity, target, params, origin,
          methodIssuer? := line.methodIssuer?, targetIssuer? := line.targetIssuer?, location := line.location}

def readBindings (resolve : Resolve) (files : List Inputs) : Result (List MethodBinding) :=
  files.flatMapM fun f => f.bindings.toList.mapM (readBinding resolve f.path)

end Vive.Frontend
