-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.CallExecution
import ViveProofs.CoreSyntax.Dispatch.Selection.Walk
import Vive.Core.Reference.SlotTransfer

/-! Compose the selected arm with the worker's actual Reference
    execution. Its result resumes at the declared continuation,
    its fault unwinds the suspended callers, and an indexed tail
    forwards an ordinary exit from the entire invocation. -/
namespace ViveProofs.CoreSyntax.Dispatch.Selection
open Vive.Core Reference
open Machine (Frame exec frame Continuation)
open SlotTransfer (restored)

def unwind (caller : Frame) (args : List Nat) (stack : List Continuation) (mem : Memory) :=
  let suspended := Frame.unwinding {caller with slots := moveArgs caller.slots args} :: stack.map (·.unwinding)
  (Destruction.unwindValues suspended).foldl (fun state value => release value state) mem

theorem Layout.argument {j : Nat} {s : Slots} {worker : CheckedProc} (l : Layout q f d pc first) (given : d.transfer = .call args y n miss)
    (hit : (operands args)[j]? = some name) (enough : q.decl.slots.length ≤ (s : Slots).size) :
    ∃ i, f.args[j]? = some i ∧ slot q i = some name ∧
      (frame worker (gatherArgs s f.args)).slots[j]? = s[i]? := by
  have supply := l.bound.2.2
  rw [given] at supply
  obtain ⟨i,sent,named⟩ := supply.1.argument hit
  obtain ⟨_,present,_⟩ := Option.map_eq_some'.mp named
  exact ⟨i,sent,named,SlotTransfer.entered_slot sent (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp present).1 enough)⟩

theorem Layout.tail_argument {s : Slots} {worker : CheckedProc} (l : Layout q f d pc first) (forward : d.transfer = .tail bad)
    (inside : i < f.args.length) (enough : q.decl.args.length ≤ (s : Slots).size) :
    (frame worker (gatherArgs s f.args)).slots[i]? = s[i]? := by
  have prefix_ := l.bound.2.2
  rw [forward] at prefix_
  have inRange : f.args[i]? = some i := by rw [prefix_.1]; simp [inside]
  exact SlotTransfer.entered_slot inRange (Nat.lt_of_lt_of_le inside (Nat.le_trans prefix_.2.1 enough))

namespace Layout
variable {q : CheckedProc} {f : Flow} {d : Vive.Source.Dispatch} {entry first : Nat} (l : Layout q f d entry first)
variable {s : Slots} {v : UInt64} (value : readArg s (.reg f.tag) = .ok v) (target : d.targets[v.toNat]? = some name)
variable {p : Checked} {worker : CheckedProc} (known : Machine.findProc p name = .ok worker) (ordinary : worker.decl.nativeLeaf.isSome = false)
include l value target known ordinary

theorem returned (done : exec p policy fuel (frame worker (gatherArgs s f.args)) [] m = .ok (.returned ok slots,after))
    (stack : List Continuation) :
    ∃ unused < fuel, ∀ extra,
      exec p policy (fuel + v.toNat + 3 + extra) ⟨q,entry,s⟩ stack m =
        exec p policy (unused+extra) ⟨q,if ok then f.ok else f.err,restored s f.args slots⟩ stack after := by
  obtain ⟨dest,⟨_,call⟩,way⟩ := l.selected (p := p) (policy := policy) (ks := stack) (m := m) value target
  obtain ⟨unused,smaller,resume⟩ :=
    Machine.prepared_call_exec ⟨q,dest,s⟩ call (prepare_empty ..) known ordinary done stack
  refine ⟨unused,smaller,fun extra => ?_⟩
  rw [show fuel + v.toNat + 3 + extra = (fuel+1+extra) + (v.toNat+2) by omega,way.executes]
  exact resume extra

/-- The selected call site determines how the suspended frame releases its retained slots. -/
theorem faulted (done : exec p policy fuel (frame worker (gatherArgs s f.args)) [] m = .ok (.fault why,after))
    (stack : List Continuation) :
    ∃ dest, Invokes q f dest name ∧ Travel p policy q s stack m entry dest (v.toNat+2) ∧
      exec p policy (fuel + v.toNat + 3) ⟨q,entry,s⟩ stack m =
        .ok (.fault why,unwind ⟨q,dest,s⟩ f.args stack after) := by
  obtain ⟨dest,inv,way⟩ := l.selected (p := p) (policy := policy) (ks := stack) (m := m) value target
  refine ⟨dest,inv,way,?_⟩
  obtain ⟨_,call⟩ := inv
  rw [show fuel + v.toNat + 3 = (fuel+1) + (v.toNat+2) by omega,way.executes]
  exact Machine.prepared_call_exec ⟨q,dest,s⟩ call (prepare_empty ..) known ordinary done stack

theorem forwarded (tail : d.transfer = .tail miss)
    (done : exec p policy fuel (frame worker (gatherArgs s f.args)) [] m = .ok (.returned ok slots,after)) :
    exec p policy (fuel + v.toNat + 4) ⟨q,entry,s⟩ [] m = .ok (.returned ok (restored s f.args slots),after) := by
  obtain ⟨unused,_,resume⟩ := l.returned value target known ordinary done []
  rw [show fuel + v.toNat + 4 = fuel + v.toNat + 3 + 1 by omega,resume]
  have ends := l.bound.2.2
  rw [tail] at ends
  have targetPc : q.code[if ok then f.ok else f.err]? = some (.ret ok) := by
    cases ok
    · exact ends.2.2.2
    · exact ends.2.2.1
  exact Library.ret targetPc

end Layout
end ViveProofs.CoreSyntax.Dispatch.Selection
