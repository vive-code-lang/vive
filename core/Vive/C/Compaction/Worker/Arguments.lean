-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Compaction.Worker.State
import Vive.C.Objects.Worker
import Vive.C.Scalar.Invocation

/-! Pass scalar values, mutable objects and shared references. For a
chain of single-member cursor wrappers, depth identifies the actual
cursor subobject carried across the call. -/
namespace Vive.C.Compaction
open Scalar (Place)

def project (p : Place) : Nat → Place
  | 0 => p
  | n+1 => .field (project p n) "f0"

structure Argument extends Scalar.Actual where
  depth : Nat
  deriving DecidableEq, Repr

abbrev Argument.value (p : Place) (depth : Nat := 0) : Argument := ⟨⟨p,false⟩,depth⟩
abbrev Argument.addr (p : Place) (depth : Nat := 0) : Argument := ⟨⟨p,true⟩,depth⟩

structure Route where
  actual : Place
  formal : Place
  writeBack : Bool

def Argument.link (arg : Argument) (param : Objects.Variable) (s : State α) : Option Route := do
  if arg.pointer != param.pointer then none else
  if param.constant && !param.pointer then
    let .reference target ← s arg.place | none
    return ⟨project target arg.depth,project (.deref (.name param.name)) arg.depth,false⟩
  else
    return ⟨project arg.place arg.depth,project param.place arg.depth,param.pointer && !param.constant⟩

def routes (s : State α) : List Argument → List Objects.Variable → Option (List Route)
  | [],[] => some []
  | a::as_,v::vs => do return (← a.link v s) :: (← routes s as_ vs)
  | _,_ => none

def send (s : State α) : List Route → State α
  | [] => fun _ => none
  | r::rs => fun p => if p = r.formal then s r.actual else send s rs p

def receive (s t : State α) : List Route → State α
  | [] => s
  | r::rs => fun p => if r.writeBack ∧ p = r.actual then t r.formal else receive s t rs p

inductive Passing where
  | pair (args : Operands)
  | list (args : List Argument)

structure Invocation (α : Type) where
  entry : State α
  resume : State α → State α

def pairFormals (params : List Objects.Variable) : Option Operands := do
  let [a,b] := params | none
  guard (a.pointer && b.pointer)
  return ⟨a.place,b.place⟩

def Passing.bind (args : Passing) (params : List Objects.Variable) (s : State α) : Option (Invocation α) := do
  match args with
  | .pair actuals =>
    let formals ← pairFormals params
    return ⟨actuals.copy formals s (fun _ => none),fun t => formals.copy actuals t s⟩
  | .list actuals =>
    let rs ← routes s actuals params
    return ⟨send s rs,fun t => receive s t rs⟩

end Vive.C.Compaction
