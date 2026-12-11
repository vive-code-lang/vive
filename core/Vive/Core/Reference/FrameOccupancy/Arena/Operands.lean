-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotNames

/-! Identify the pools, views and ticket parents in a procedure declaration. -/
namespace Vive.Core.Reference.Ownership.Arena

namespace Linear

inductive Role where
  | pool | view | ticket
  deriving DecidableEq, Repr

@[inline] def operand? : Ty → Option (Role × Ty)
  | .destinations t => some (.pool,t)
  | .ref (.destinations t) => some (.view,t)
  | .destination t => some (.ticket,t)
  | _ => none

def role (d : Proc) (i : Nat) := (operand? (Check.slotAt d i).ty).map Prod.fst

/-- Scan the whole declaration in slot order without searching a list for
    each position. -/
def registers (d : Proc) : List Nat :=
  let slots := d.slots.toArray
  (List.range slots.size).filter fun i => (operand? slots[i]!.ty).isSome

theorem mem_registers : i ∈ registers d ↔ i < d.slots.length ∧ (role d i).isSome := by
  simp [registers,role,Check.slotAt_eq,getElem!_def]

def arguments (d : Proc) := (registers d).filter fun i => i < d.args.length

def Kind (d : Proc) (i : Nat) (r : Role) := i ∈ registers d ∧ role d i = some r

/-- A single-slot check can read its declared role directly. -/
instance : Decidable (Kind d i k) :=
  decidable_of_iff (i < d.slots.length ∧ role d i = some k) ⟨
    fun ⟨inside,typed⟩ => ⟨mem_registers.mpr ⟨inside,by simp [typed]⟩,typed⟩,
    fun ⟨member,typed⟩ => ⟨(mem_registers.mp member).1,typed⟩⟩

end Linear

namespace Scoped
open Linear (Kind role)

def itemType (d : Proc) (i : Nat) :=
  (Linear.operand? (Check.slotAt d i).ty).elim .word Prod.snd

/-- Look up the exact view named by an authored ticket declaration. -/
def parent (d : Proc) (i : Nat) : Option Nat :=
  let src := (Check.slotAt d i).exactRoot?.bind (fun name => (Check.slotIndex d name).toOption)
  match src with
  | some j => if role d i = some .ticket ∧ Kind d j .view then some j else none
  | none => none

end Scoped

end Vive.Core.Reference.Ownership.Arena
