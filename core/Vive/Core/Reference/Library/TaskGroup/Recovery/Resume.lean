-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Reply

/-! Call preflight and resumption for queue recovery. A refused
    close restores the same retry frame including its vacant
    destination and its exclusively held root. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open Provider (save Oracle Execution Invocation Continues)
open Machine (Stop frame)
open ParallelReturn (resumeCaller)
variable (l : Linked p q) (s : Scope)

def Linked.wait : Machine.Frame := ⟨q,l.retry,waiting s⟩
def Linked.finish (jobs : Value) : Machine.Frame := ⟨q,l.done_,result jobs⟩

include l

theorem Linked.begin : frame q (args s) = ⟨q,0,args s⟩ := by
  simp [frame,entry_vacant_locals l.entry]

theorem Linked.first :
    Execution p policy oracle (frame q (args s)) [] m h stop mem k ↔
      ∃ reply n u, Invocation p policy oracle l.release.proc (alone (share s)) m h reply n u ∧
        Continues p policy oracle (save (frame q (args s)) [1] [] l.retry l.retry) [] reply n u stop mem k := by
  rw [l.begin s]
  exact Execution.invoked (f := ⟨q,0,args s⟩) l.drop rfl (resolves l.release)

theorem Linked.released (seen : Prefix gone slots) :
    resumeCaller (save (frame q (args s)) [1] [] l.retry l.retry) true slots = l.wait s := by
  rw [l.begin s]
  change Machine.Frame.mk q l.retry #[share s,slots[0]!,none] = _
  rw [seen.read 0 (by decide)]; rfl

theorem Linked.repeat_ :
    Execution p policy oracle (l.wait s) [] m h stop mem k ↔
      ∃ reply n u, Invocation p policy oracle l.close.proc (raw (share s)) m h reply n u ∧
        Continues p policy oracle (save (l.wait s) [0,2] [] l.done_ l.retry) [] reply n u stop mem k :=
  Execution.invoked (f := l.wait s) l.again rfl (resolves l.close)

theorem Linked.resumes (seen : Prefix (restored s jobs ok) slots) :
    resumeCaller (save (l.wait s) [0,2] [] l.done_ l.retry) ok slots =
      if ok then l.finish jobs else l.wait s := by
  change Machine.Frame.mk q (if ok then l.done_ else l.retry) #[slots[0]!,none,slots[1]!] = _
  have size : (restored s jobs ok).size = 2 := by cases ok <;> rfl
  rw [seen.read 0 (by omega),seen.read 1 (by omega)]
  cases ok <;> rfl

theorem Linked.end_ :
    Execution p policy oracle (l.finish jobs) [] m h stop mem k ↔
      stop = .returned true (result jobs) ∧ mem = m ∧ k = h := by
  have call : Machine.advance p policy (l.finish jobs) [] m = .ok (.stop (.returned true (result jobs)) m) := by
    simp [Machine.advance,finish,l.last,pure,Except.pure]
  exact Execution.after call

end Vive.Core.Reference.Library.TaskGroup.Recovery
