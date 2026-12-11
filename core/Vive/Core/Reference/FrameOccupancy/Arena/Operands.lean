-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames

/-! Identify the pools, views and ticket parents in a procedure declaration. -/
namespace Vive.Core.Reference.Ownership.Arena

namespace Linear

inductive Role where
  | pool | view | ticket
  deriving DecidableEq, Repr

def role (d : Proc) (i : Nat) : Option Role :=
  match (Check.slotAt d i).ty with
  | .destinations _ => some .pool
  | .ref (.destinations _) => some .view
  | .destination _ => some .ticket
  | _ => none

def registers (d : Proc) := (List.range d.slots.length).filter fun i => (role d i).isSome
def arguments (d : Proc) := (registers d).filter fun i => i < d.args.length

def Kind (d : Proc) (i : Nat) (r : Role) := i ∈ registers d ∧ role d i = some r
instance : Decidable (Kind d i k) := by unfold Kind; infer_instance

end Linear

namespace Scoped
open Linear (Kind role)

def itemType (d : Proc) (i : Nat) :=
  match (Check.slotAt d i).ty with
  | .destinations t | .ref (.destinations t) | .destination t => t
  | _ => .word

/-- Look up the exact view named by an authored ticket declaration. -/
def parent (d : Proc) (i : Nat) : Option Nat :=
  let src := (Check.slotAt d i).exactRoot?.bind (fun name => (Check.slotIndex d name).toOption)
  match src with
  | some j => if role d i = some .ticket ∧ Kind d j .view then some j else none
  | none => none

end Scoped

end Vive.Core.Reference.Ownership.Arena
