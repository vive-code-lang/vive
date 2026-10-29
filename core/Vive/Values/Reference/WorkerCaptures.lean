-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.FiniteWorker.Captures
import Vive.Values.Reference.ParallelReturn

/-! Bind the Wire capture check to a whole-argument call in the reference machine. -/
namespace Vive.Values.Reference.WorkerCaptures
open FiniteWorker.Captures

private theorem selected {j i : Nat} {callee : CheckedProc} {indices : List Nat} {caller : Machine.Frame}
    (form : indices[j]? = some i) :
    (Machine.frame callee ((indices.map fun n => caller.slots[n]!).toArray)).slots[j]? =
      some (caller.slots[i]!) := by
  have within : j < (indices.map fun n => caller.slots[n]!).toArray.size := by
    simpa using (List.getElem?_eq_some_iff.mp form).1
  change (entrySlots callee ((indices.map fun n => caller.slots[n]!).toArray))[j]? = _
  rw [entrySlots, Array.getElem?_append_left within]
  simp [form]

/-- At the actual machine push of a whole-argument worker, every formal gets
    the entire selected caller value. Under the ordinary entry occupancy rule,
    each extra formal whose type has a hidden path is physically vacant. -/
theorem push {program : Checked} {policy : RunPolicy} {yes no fuel : Nat}
    {tx rx : Slot} {extra : List Slot} {sender receiver : Ty → Bool} {children : Ty → Option (List Ty)}
    {caller : Machine.Frame} {arm : Parallel.Arm} {callee : CheckedProc}
    (worker : ParallelReturn.WorkerFrame program policy caller arm yes no)
    (resolved : Machine.findProc program arm.name = .ok callee)
    (ordinary : callee.decl.foreignSymbol.isSome = false)
    (formals : callee.decl.args = tx :: rx :: extra)
    (accepted : twoPorts sender receiver children fuel callee.decl.args = true)
    (occupancy : ∀ (j i : Nat) (f : Slot), arm.slots[j]? = some i → callee.decl.args[j]? = some f →
      (caller.slots[i]!).isSome = f.live)
    (stack : List Machine.Continuation) (mem : Memory) :
    ∃ (next : Machine.Frame) (saved : Machine.Continuation),
      Machine.advance program policy caller stack mem = .ok (.next next (saved :: stack) mem) ∧
      next.proc = callee ∧ next.pc = 0 ∧
      (∀ (j i : Nat), arm.slots[j]? = some i → next.slots[j]? = some (caller.slots[i]!)) ∧
      (∀ (j i : Nat) (f : Slot), arm.slots[j+2]? = some i → extra[j]? = some f → Hidden children f.ty →
        next.slots[j+2]?.join = none) := by
  obtain ⟨saved, entered, _⟩ := worker callee resolved ordinary stack mem
  refine ⟨_, saved, entered, rfl, rfl, fun _ _ h => selected h, ?_⟩
  intro j i f argument position hidden
  have source : callee.decl.args[j+2]? = some f := by simp [formals, position]
  have present := occupancy (j+2) i f argument source
  have covered := twoPorts_extra (formals ▸ accepted) (List.mem_of_getElem? position)
  have vacant : f.live = false := by
    cases bit : f.live with
    | false => rfl
    | true => exact False.elim (covered bit hidden)
  rw [selected argument]
  cases value : caller.slots[i]! with
  | none => rfl
  | some v => simp [value, vacant] at present

end Vive.Values.Reference.WorkerCaptures
