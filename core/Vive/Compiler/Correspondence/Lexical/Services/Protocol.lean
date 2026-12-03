-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Services.Contract
import Vive.Compiler.Correspondence.Lexical.Borrowed.Frontend

/-! The ordinary outcome protocol uses either a declared singleton or the
    published word lanes. The constructor ordinal and payload capacity
    come from the client's own type. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core (Result)
namespace Services

abbrev Return := Bool → Result Scalar

def slot (i : Nat) := Scalar.var (.slot i)

def packed (t : Surface.TypeEnv) (ty : Surface.Ty) (plan : Surface.Provider.CallPlan) : Return := fun ok => do
  let shape ← Shape.read t ty
  let tag := if ok then "Ok" else "Err"
  let some ord := (t.alternatives ty).findIdx? (·.1 == tag) | throw s!"missing result alternative '{tag}'"
  if plan.stored.isSome then throw "expected a word payload protocol"
  let edge := plan.edge ok
  let payload := match edge.singleton with
    | some w => [Scalar.lit w.toUInt64]
    | none => edge.outputs.toList.map slot
  return .restrict shape (.variant ord (shape.width-1) payload)

def projected (result : Shape) (locations : List Nat) : Return := fun ok =>
  .ok (if ok then .restrict result (.tuple (locations.map slot)) else .refuse)

structure Inputs where
  words : List (Nat × Scalar) := []
  views : List (Nat × Loan) := []

private def formals (t : Surface.TypeEnv) (ty : Surface.FunctionType) : Result Borrowed.Formals :=
  ty.params.toList.flatMapM fun (n,param) => do
    if let .view k := param then return [.view n k]
    return List.replicate (← Shape.read t param).width .word

private def read (i : Nat) : Borrowed.Formals → List Nat → List Loan → Result Inputs
  | [],[],[] => .ok {}
  | .word::fs,h::hs,loans => do
    let term := Scalar.project ⟨i,.atom .word⟩ (.var .actuals)
    let args ← read (i+1) fs hs loans
    return {args with words := (h,term) :: args.words}
  | .view _ _::fs,h::hs,v::vs => do
    if v.window then throw "expected a whole incoming view"
    let args ← read i fs hs vs
    return {args with views := (h,v) :: args.views}
  | _,_,_ => .error "service argument shape mismatch"

def inputs (t : Surface.TypeEnv) (ty : Surface.FunctionType) (homes : Option (List Nat)) (loans : List Loan) :
    Result (Inputs × Nat) := do
  let schema ← formals t ty
  let args ← read 0 schema (homes.getD (List.range schema.length)) loans
  return (args,schema.length)

def Inputs.bind (args : Inputs) (body : Scalar) :=
  args.words.foldr (fun (i,w) body => Scalar.withVar (.slot i) w body) body

def Inputs.access (args : Inputs) (i : Nat) (op : Access) (operands : List Scalar := []) : Result Scalar := do
  let some loan := args.views.lookup i | throw "expected a supplied view"
  return .invoke (.access loan.name op) operands

end Services

end Vive.Compiler.Correspondence.Lexical
