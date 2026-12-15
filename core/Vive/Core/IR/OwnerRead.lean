-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core

/-- A caller can preserve this input when the listed type arguments
    contain no destination arena in storage. -/
structure OwnerRead where
  position : Nat
  withoutDestinations : List Nat
  deriving Repr, Inhabited

/-- A grant for this position covers all previously permitted substitutions
    when it requires only a subset of the original conditions. -/
def OwnerRead.coveredBy (required : OwnerRead) (grants : List OwnerRead) : Bool :=
  grants.any fun g =>
    g.position == required.position && g.withoutDestinations.all required.withoutDestinations.contains

/-- An input check can instantiate a worker outside the executable graph.
    Private reads expose their triggering type argument instead of a slot. -/
inductive ReadTrigger where
  | input : Nat → ReadTrigger
  | scalar : Nat → ReadTrigger
  | storage : Nat → ReadTrigger
  deriving DecidableEq, Hashable, Ord, Repr, Inhabited

/-- A worker's own read can constrain another type argument whenever
    the positional checks in this row apply together. -/
structure ConditionalRead where
  ifChecked : List ReadTrigger
  withoutDestinations : Option Nat
  deriving Ord, Repr, Inhabited

/-- Frame projection can hide a physical coordinate from the public caller. -/
def projectTriggers (positions : List Nat → List Nat) : List ReadTrigger → List (List ReadTrigger)
  | .input i :: roles =>
    match positions [i] with
    | [] => [roles]
    | slots => slots.map fun j => .input j :: roles
  | roles => [roles]

def projectRead (positions : List Nat → List Nat) (duty : ConditionalRead) : List ConditionalRead :=
  (projectTriggers positions duty.ifChecked).map fun roles => {duty with ifChecked := roles}

end Vive.Core
