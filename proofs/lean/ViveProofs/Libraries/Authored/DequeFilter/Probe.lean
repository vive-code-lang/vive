-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Frame

namespace ViveProofs.Libraries.Authored.DequeFilter
open Vive.Core Reference Library Collection

theorem started (r : Ring.Request) : Plan.start.spec r.input = start r := by
  have same : r.ring.bucket 0 = r.ring.head := by
    have h := r.valid.head
    unfold Ring.Data.bucket Cycle.after; split <;> omega
  have init : value r.input (Plan.role Ring.Plan.row Ring.Plan.head Ring.Plan.head Ring.Plan.len) =
      (Scan.initial r).role := by
    rw [role,r.cells,r.head,r.length]
    simp [Scan.role,Scan.initial,Scan.src,Scan.dst,Scan.written,Scan.left,same,
      Scan.table,Scan.result,Ring.Data.storage,Scan.count]
  simp only [Plan.start,Contract.spec,Contract.answer,success,Adapter.Diagram.eval,interpret,List.map_cons,
    Option.map,init,r.ring_]; rfl

theorem Cursor.probed (c : Cursor) : Plan.probe.spec c.input = c.probe := by
  have root : value c.input Plan.scan.ref = Value.reference c.toScan.role := congrArg Value.reference (c.old _)
  by_cases a : c.toScan.active
  · have cell : Ring.Plan.src.get c.input (index c.input Plan.src)=some c.toScan.item := by
      unfold Cursor.input; rw [c.read_]; change (c.cells[c.toScan.src]?).join=_
      rw [c.sound.live a];rfl
    have yes : Question.test c.input (.has Ring.Plan.src Plan.src) := by rw [Laws.has,cell];rfl
    have loan : value c.input (Sequence.loan Ring.Plan.src Plan.src)=Value.reference c.toScan.item := by
      rw [Laws.loanValue,cell];rfl
    simp only [Plan.probe,Contract.spec,Contract.answer,success,Adapter.Diagram.eval,
      zero,yes,a,not_true_eq_false,↓reduceIte,interpret,List.map_cons,Option.map,root,loan,probe];rfl
  · simp only [Plan.probe,Contract.spec,Contract.answer,refuse,Adapter.Diagram.eval,
      zero,a,not_false_eq_true,↓reduceIte,interpret,List.map_cons,Option.map,root,probe];rfl

theorem Pending.left (p : Pending) : Plan.leave.spec p.input = p.leave := by
  simp only [Plan.leave,Contract.spec,Contract.answer,success,Adapter.Diagram.eval,
    interpret,List.map_cons,Option.map,input,Cursor.old,Cursor.held]; rfl

end ViveProofs.Libraries.Authored.DequeFilter
