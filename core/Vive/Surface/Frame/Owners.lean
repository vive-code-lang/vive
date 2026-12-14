-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Token

namespace Vive.Surface.Frame

/-- Actions at a scope boundary. A moved record is restored on refusal alone. -/
structure Close where
  id : Nat
  words : List String
  onSuccess : Bool
  site : Site

/-- A private copy or a nested lender belongs to the input that acquired it.
    A transfer needs cleanup until entry or when the callee returns it. -/
structure TemporaryOwner extends Close where
  formal : String

def TemporaryOwner.returned (fields : Std.HashSet String) (o : TemporaryOwner) :=
  o.onSuccess || fields.contains o.formal

def TemporaryOwner.lent (lenders : List String) (o : TemporaryOwner) :=
  o.onSuccess && lenders.contains o.formal

structure InputOwners where
  since : Nat
  formal : String := ""
  owners : Array TemporaryOwner := #[]

/-- Attribute the preceding operand's new obligations in acquisition order. -/
@[inline] def InputOwners.advance (s : InputOwners) (steps : List Close) (formal := "") : InputOwners :=
  let since := (steps.head?.map (·.id)).getD 0
  if since ≤ s.since then {s with formal}
  else
    let held := steps.takeWhile (·.id > s.since)
    let owners := held.foldr (fun step os => os.push ⟨step,s.formal⟩) s.owners
    ⟨since,formal,owners⟩

end Vive.Surface.Frame
