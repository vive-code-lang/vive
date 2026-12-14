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

end Vive.Core
