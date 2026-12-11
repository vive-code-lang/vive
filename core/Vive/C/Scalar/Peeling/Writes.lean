-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Invocation
import Vive.C.Scalar.Worker.Body

/-! The outer scalar cells that an instruction can modify. A temporary
    lives in the compound statement and disappears after its transfer. -/
namespace Vive.C.Scalar.Peeling

def target (addr : Address) : Object → Option Nat
  | .temp _ => none
  | .outer p => some (addr p)

def writes (addr : Address) : Action → Option Nat
  | .assign p _ | .overflow _ _ _ p _ => target addr p
  | _ => none

def Stable (addr : Address) (i : Nat) : Block → Prop
  | .ret _ => True
  | .transfer f => ∀ a ∈ f.body, writes addr a ≠ some i
  | .call site => site.referent addr i = none

instance : Decidable (Stable addr i b) := by cases b <;> unfold Stable <;> infer_instance

def destination : Action → Option String
  | .branch _ l | .overflow _ _ _ _ l => some l
  | _ => none

def edges : Block → List String
  | .ret _ => []
  | .call site => [site.yes,site.no]
  | .transfer f => f.next :: f.body.filterMap destination

end Vive.C.Scalar.Peeling
