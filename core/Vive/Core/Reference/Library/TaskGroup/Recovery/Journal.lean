-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Recovery.Replay

/-! An exact recovery receipt consists of one share release, all
    refused closes and the final successful close of that key.
    It returns the remaining queue and retires its descriptor. -/
namespace Vive.Core.Reference.Library.TaskGroup.Recovery

open Provider (Oracle Execution recording)
open Machine (frame)
open Dialogue (Exchange emitted)

def Receipt (oracle : Oracle σ) (s : Scope) (jobs : Value) (m : Memory) (h k : σ) (xs : List Exchange) :=
  ∃ ok u n, oracle (.external SharedCell.Operation.release.symbol) (rawArgs s .release) m h (answer s .release jobs ok m) u ∧
    closes s oracle jobs m u n k ∧ xs = event s .release jobs ok :: replies s jobs n

variable {s : Scope} {oracle : Oracle σ} {load : σ → Store}
  (l : Linked p q) (port : Ports p oracle load s.id.queue s.element) (ty : l.element = s.element)
  (state : s.lent.ready load jobs flag h)
include l port ty state

theorem Linked.collected
    (run : Execution p policy (recording oracle emitted) (frame q (args s)) [] m (h,[]) stop mem (k,xs)) :
    Receipt oracle s jobs m h k xs ∧ stop = .returned true (result jobs) ∧ mem = SharedCell.dispose m ∧
      load k = s.state .closed flag := by
  obtain ⟨reply,a,⟨u,es⟩,call,tail⟩ := (l.first s).mp run
  obtain ⟨ok,⟨raw,release_⟩,⟨slots,rfl,seen⟩,next,rfl⟩ := l.dropped port state call
  simp only [Provider.Continues,l.released s seen] at tail
  obtain ⟨n,tries,log,tag,store_,mem⟩ := l.closing port ty next tail
  rw [release_] at log
  exact ⟨⟨ok,u,n,raw,tries,log⟩,tag,mem,store_⟩

theorem Linked.recover (issued : Receipt oracle s jobs m h k xs) :
    Execution p policy (recording oracle emitted) (frame q (args s)) [] m (h,[])
      (.returned true (result jobs)) (SharedCell.dispose m) (k,xs) := by
  obtain ⟨ok,u,n,raw,tries,rfl⟩ := issued
  let log := [event s .release jobs ok]
  have first : Sent s oracle .release jobs ok m (h,[]) (u,log) := ⟨raw,rfl⟩
  obtain ⟨reply,mem,call⟩ := first.run (policy := policy) (f := l.release) port rfl rfl (fun no => by cases no)
  obtain ⟨_,_,⟨slots,rfl,seen⟩,next,rfl⟩ := l.dropped port state call
  refine (l.first s).mpr ⟨_,_,_,call,?_⟩
  simp only [Provider.Continues,l.released s seen]
  exact l.replay port ty next tries log

theorem Linked.recorded :
    Execution p policy (recording oracle emitted) (frame q (args s)) [] m (h,[]) stop mem (k,xs) ↔
      Receipt oracle s jobs m h k xs ∧ stop = .returned true (result jobs) ∧ mem = SharedCell.dispose m ∧
        load k = s.state .closed flag :=
  ⟨l.collected port ty state,fun ⟨calls,tag,after,_⟩ => tag.symm ▸ after.symm ▸ l.recover port ty state calls⟩

theorem Linked.returns :
    Execution p policy oracle (frame q (args s)) [] m h stop mem k ↔
      (∃ xs, Receipt oracle s jobs m h k xs) ∧ stop = .returned true (result jobs) ∧ mem = SharedCell.dispose m ∧
        load k = s.state .closed flag := by
  rw [Execution.log_iff emitted []]
  simp only [l.recorded port ty state,exists_and_right]

end Vive.Core.Reference.Library.TaskGroup.Recovery
