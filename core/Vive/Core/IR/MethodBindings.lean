-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core

structure MethodBinding where
  method : String
  types : List Ty
  /-- The number of trailing type arguments supplied by a concrete caller. -/
  openArity : Nat := 0
  /-- An interface impl may bind a nominal constructor's parameters. -/
  params : List String := []
  target : String
  origin : String
  location : String
  deriving Repr, Inhabited

/-- Substitute an ordered type tuple under one shared assignment. -/
def TypeBindings.substTuple (types : List Ty) (bs : List (String × Ty)) :=
  types.map (·.subst bs)

@[inline] private def TypeBindings.specializeTuple (types : List Ty) (bs : List (String × Ty)) :=
  match bs with
  | [] => types
  | _ => substTuple types bs

@[csimp] private theorem TypeBindings.substTuple_eq : TypeBindings.substTuple = TypeBindings.specializeTuple := by
  funext types bs
  cases bs <;> simp [substTuple, specializeTuple, Ty.subst_empty]

/-- An interface implementation for every application of a receiver
    constructor. Its arguments determine the associated types and worker. -/
structure InterfaceImpl where
  params : List String
  associated : List Ty
  target : String
  deriving BEq, Repr, Inhabited

def InterfaceImpl.types (f : InterfaceImpl) (args : List Ty) :=
  match f.associated with
  | [] => []
  | types => TypeBindings.substTuple types (f.params.zip args)

/-- A signature requires a binding. An ordinary generic keeps its checked body
    for every tuple without a binding. Exact tuples precede a nominal policy’s open implementation. -/
structure ProcedureBindings where
  hasDefault : Bool
  targets : List (List Ty × String) := []
  receivers : List (Ty × String) := []
  families : List (String × InterfaceImpl) := []
  deriving Repr, Inhabited

/-- Registered implementations in exact-tuple, fixed-receiver and
    generic-family order. An ordinary default retains its own body. -/
def ProcedureBindings.implementations (b : ProcedureBindings) : List String :=
  b.targets.map Prod.snd ++ b.receivers.map Prod.snd ++ b.families.map (·.2.target)

def ProcedureBindings.receiverTarget? (b : ProcedureBindings) (types : List Ty) : Option String :=
  if b.hasDefault then none else types.head?.bind fun receiver => b.receivers.lookup receiver

def ProcedureBindings.familyTarget? (b : ProcedureBindings) (types : List Ty) :
    Option (String × List Ty) := if b.hasDefault then none else do
  let .named n args :: associated := types | none
  let f ← b.families.lookup n
  guard (args.length == f.params.length && f.types args == associated)
  return (f.target,args)

abbrev MethodTable := List (String × ProcedureBindings)

def MethodTable.target? (methods : MethodTable) (name : String) (types : List Ty) : Option String :=
  (methods.lookup name).bind (·.targets.lookup types)

end Vive.Core
