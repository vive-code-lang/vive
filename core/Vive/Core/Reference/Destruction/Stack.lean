-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Destruction.Inventory
import Vive.Core.Reference.Destruction.Unwind

/-! Account for every value visited when the current frame and its
    suspended callers unwind. -/
namespace Vive.Core.Reference.Destruction

def Accounts (frames : List Machine.Frame) (entries : List (Value × Inventory)) : Prop :=
  AccountsFor (unwindValues frames) entries

theorem stack_accounts (frames : List Machine.Frame) : ∃ entries, Accounts frames entries :=
  accountsFor_exists _

theorem unwind_inventory {frames : List Machine.Frame} (held : Accounts frames entries) (m : Memory) :
    (unwindValues frames).foldl (fun state v => release v state) m = (total entries).apply m :=
  release_values held m

/-- A fault appends precisely the owners and host handles of the current and saved frames,
    returns the recorded capacity and preserves the rest of memory. -/
theorem fault_inventory (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (fault : f.proc.code[f.pc]? = some .fault)
    (held : Accounts (f.unwinding :: stack.map (·.unwinding)) entries) :
    ∃ message, Machine.advance p policy f stack m = .ok (.stop (.fault message) ((total entries).apply m)) := by
  obtain ⟨message,ran⟩ := fault_unwind p policy f stack m fault
  exact ⟨message, by rw [ran,unwind_inventory held]⟩

end Vive.Core.Reference.Destruction
