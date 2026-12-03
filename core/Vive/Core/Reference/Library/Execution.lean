-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.WorkerExecution

/-! Compose properties of the actual Reference instructions of a library
    operation. A caller observes the returned argument prefix. The worker
    can use arbitrary additional slots for its own implementation. -/
namespace Vive.Core.Reference.Library
open Machine

abbrev word (v : UInt64) : Option Value := some (.word v)
abbrev words (xs : Subarray UInt64) : Option Value := some (.span xs)

abbrev run (p : Checked) (policy : RunPolicy) (proc : CheckedProc) (mem : Memory)
    (fuel pc : Nat) (s : Slots) := exec p policy fuel ⟨proc,pc,s⟩ [] mem

theorem advance_step (site : proc.code[pc]? = some (.step op yes no))
    (ran : runOp policy s mem op = .ok ⟨ok,t,after⟩) :
    advance p policy ⟨proc,pc,s⟩ stack mem = .ok (.next ⟨proc,if ok then yes else no,t⟩ stack after) := by
  cases op <;> first | contradiction | simp [advance,site,ran,bind,Except.bind,pure,Except.pure]

theorem step (site : proc.code[pc]? = some (.step op yes no))
    (ran : runOp policy s mem op = .ok ⟨ok,t,after⟩) :
    run p policy proc mem (n+1) pc s = run p policy proc after n (if ok then yes else no) t := by
  simp [run,exec,advance_step site ran,bind,Except.bind]

theorem jump (site : proc.code[pc]? = some (.jump dst)) :
    run p policy proc mem (n+1) pc s = run p policy proc mem n dst s := by
  simp [run,exec,advance,site,bind,Except.bind,pure,Except.pure]

theorem ret (site : proc.code[pc]? = some (.ret ok)) :
    run p policy proc mem (n+1) pc s = .ok (.returned ok s,mem) := by
  simp [run,exec,advance,site,bind,Except.bind,pure,Except.pure]

theorem more (done : exec p policy n f stack mem = .ok result) (bound : n ≤ fuel) :
    exec p policy fuel f stack mem = .ok result := by
  induction n generalizing f stack mem fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨next,advanced,rest⟩ := Result.bind_ok done
      rw [exec,advanced]
      cases next <;> first | exact rest | exact ih rest (by omega)

/-- Exact values of the caller-visible slots, including vacancy on refusal. -/
def Prefix (publicSlots returned : Slots) := returned.toList.take publicSlots.size = publicSlots.toList

theorem Prefix.get (h : Prefix publicSlots returned) (i : Nat) (hi : i < publicSlots.size) :
    returned[i]? = publicSlots[i]? := by
  simpa [List.getElem?_take, hi] using congrArg (fun xs => xs[i]?) h

theorem Prefix.read (h : Prefix publicSlots returned) (i : Nat) (hi : i < publicSlots.size) :
    returned[i]! = publicSlots[i]! := by
  rw [Array.getElem!_eq_getD,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,h.get i hi]

/-- The complete return effect on public slots and the whole memory. -/
def Returns (p : Checked) (policy : RunPolicy) (fuel : Nat) (f : Frame) (mem : Memory)
    (ok : Bool) (out : Slots) (after : Memory) :=
  ∃ slots, exec p policy fuel f [] mem = .ok (.returned ok slots, after) ∧ Prefix out slots

theorem Returns.extend (ran : Returns p policy n f mem ok out after) (enough : n ≤ fuel) :
    Returns p policy fuel f mem ok out after := by
  obtain ⟨slots,h,g⟩ := ran
  exact ⟨slots,more h enough,g⟩

end Vive.Core.Reference.Library
