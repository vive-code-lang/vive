-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.IndexedExact

namespace Vive.Analysis.SavedSlots

abbrev Slot := Nat × Nat
abbrev Slots := _root_.Std.HashSet Slot
abbrev Adjacent := _root_.Std.HashMap Slot (List Slot)

/-- Physical rows that can carry a nonempty saved-word stack. -/
abbrev Plan := Slots

def Plan.mayHold (plan : Plan) (proc slot : Nat) : Bool :=
  plan.contains (proc,slot)

def connect (adj : Adjacent) (a b : Slot) : Adjacent :=
  (adj.alter a (fun ns => b :: ns.getD [])).alter b (fun ns => a :: ns.getD [])

/-- A child sees the same rows while it runs and leaves them in its caller's
    slots on either return. A move exchanges entire rows, including their banks
    and saved words; the destination may itself have saved words while vacant. -/
def closure (seeds : Slots) (adj : Adjacent) : Plan :=
  Reachable.visit adj {} seeds.toList

/-- A slot is marked exactly when a chain of aliases connects it to a seed. -/
theorem closure_exact (seeds : Slots) (adj : Adjacent) (v : Slot) :
    (closure seeds adj).mayHold v.1 v.2 ↔ Reachable.Path adj (· ∈ seeds) v := by
  simpa only [Plan.mayHold,closure,Std.HashSet.mem_toList] using Reachable.visit_exact adj seeds.toList v

end Vive.Analysis.SavedSlots
