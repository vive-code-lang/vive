-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Machine

/-! A fault releases live slots in reverse order in each frame. It visits
    the current frame before saved callers, from nearest to oldest. -/
namespace Vive.Core.Reference.Destruction

/-- Order of live slots actually visited when unwinding these frames. -/
def unwindValues (frames : List Machine.Frame) :=
  frames.flatMap (fun frame => (frame.slots.toList.filterMap id).reverse)

private def slotsRelease (f : Machine.Frame) (m : Memory) :=
  f.slots.foldr (fun slot state => slot.elim state (fun v => release v state)) m

private theorem slots_in_order (f : Machine.Frame) (m : Memory) :
    slotsRelease f m = ((f.slots.toList.filterMap id).reverse).foldl (fun s v => release v s) m := by
  rw [List.foldl_reverse, slotsRelease, ← Array.foldr_toList, List.foldr_filterMap]
  congr 1
  funext slot state
  cases slot <;> rfl

private theorem frames_in_order (frames : List Machine.Frame) (m : Memory) :
    frames.foldl (fun state f => slotsRelease f state) m =
      (unwindValues frames).foldl (fun state v => release v state) m := by
  induction frames generalizing m with
  | nil => rfl
  | cons f fs ih =>
    simp only [unwindValues, List.flatMap_cons, List.foldl_append, List.foldl_cons]
    rw [ih, slots_in_order]
    rfl

/-- Unwinding these frames applies their entire destruction inventory. -/
theorem fault_unwind (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack : List Machine.Continuation) (m : Memory) (fault : f.proc.code[f.pc]? = some .fault) :
    ∃ message, Machine.advance p policy f stack m = .ok (.stop (.fault message)
      ((unwindValues (f :: stack.map (·.caller))).foldl (fun state v => release v state) m)) := by
  rw [← frames_in_order]
  simp only [Machine.advance, fault, List.foldl_cons, List.foldl_map]
  exact ⟨_, rfl⟩

/-- Adding suspended callers to a fault preserves its diagnostic and releases
    precisely their live slots in the machine's usual destruction order. -/
theorem fault_with_callers (p : Checked) (policy : RunPolicy) (f : Machine.Frame)
    (stack extra : List Machine.Continuation) (m : Memory)
    (fault : f.proc.code[f.pc]? = some .fault)
    (step : Machine.advance p policy f stack m = .ok (.stop (.fault why) after)) :
    Machine.advance p policy f (stack ++ extra) m = .ok (.stop (.fault why)
      ((unwindValues (extra.map (·.caller))).foldl (fun state value => release value state) after)) := by
  simp only [Machine.advance,fault,pure,Except.pure] at step ⊢
  cases step
  rw [List.foldl_append, ← frames_in_order, List.foldl_map]
  rfl

end Vive.Core.Reference.Destruction
