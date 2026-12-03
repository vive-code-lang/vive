-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Restored
import Vive.Core.Reference.FrameOccupancy.Execution

/-! The isolated callback’s frame certificate accounts for each
    owner identity, host handle and unit of storage. Its only
    owning output is the payload returned to the lane. -/
namespace Vive.Core.Reference.Library.TaskGroup.Group

open Ownership (Asset Balance)
open FrameOccupancy.Composition (Inputs)
open Lane (Worker computes suitable workArgs worked)
variable {f : Dialogue.Method p dst}

private theorem public_ (a : Asset) (seen : Prefix vals slots) (end_ : ∀ i, vals.size ≤ i → a.slot slots[i]! = 0) :
    a.frame slots = a.frame vals := by
  have zero : weight a.slot (slots.toList.drop vals.size) = 0 := by
    apply weight.zero
    intro v mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    simp only [List.getElem_drop,Array.getElem_toList]
    have within : vals.size+i < slots.size := by simp only [List.length_drop,Array.length_toList] at hi; omega
    simpa [getElem!_pos slots (vals.size+i) within] using end_ (vals.size+i) (by omega)
  unfold Asset.frame
  rw [← List.take_append_drop vals.size slots.toList,weight.append,zero,Nat.add_zero,seen]

theorem effect (w : Lane.Worker source f) (ok_ : suitable f job) (funds : Asset.capacity.value job ≤ m.held)
    (run : computes f pol job m ok val after) :
    Balance (fun a => a.value job) m (fun a => a.value val) after := by
  obtain ⟨_,slots,ran,seen⟩ := run
  obtain ⟨_,history,site⟩ := history_of_exec ran
  have outputs := FrameOccupancy.Composition.suppliedReturn w.frames f.selected ok_ (Provider.History.lift history) site
  have len : f.proc.decl.args.length = (worked ok val).size := by
    rw [←ok_.arity]; cases ok <;> rfl
  have last (a : Asset) : a.frame slots = a.value val := by
    rw [public_ a seen (fun i hi => outputs.free a (len.symm ▸ hi))]
    cases ok <;> simp [worked,Asset.frame]
  have first (a : Asset) : a.frame (workArgs job) = a.value job := by simp [workArgs,Asset.frame]
  have h := w.frames.owners f.selected ok_ (by rw [first]; exact funds) ran
  exact ⟨h.1,fun a => by simpa only [Ownership.remaining,first,last] using h.2 a⟩

noncomputable def inventory (r : Claim.Request) (a : Asset) := a.value r.original + a.value (published r) + a.quota 1

end Vive.Core.Reference.Library.TaskGroup.Group
