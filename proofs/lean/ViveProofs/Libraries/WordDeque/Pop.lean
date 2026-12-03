-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Pop.Reader

/-! S-LIBRARY-030. The same effect describes a pop from the deque
    and a step of its owning iterator, in either direction. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def popContract (q : Pop.Operation) : Contract where
  parameters := [(.edit,if q.kind = .iter then named "IntoIter" else collection.resource)]
  result := .result (named "Value") (named "Empty")

abbrev PopCertificate (s : Supplied.Snapshot) (root : String) (q : Pop.Operation) :=
  Bound s root (popContract q) (finalized (if q.kind = .iter then intoOwner else dequeOwner)) (fun p proc => Pop.Certificate p proc q)

def inspectPop (t : Supplied.Translation s root) (q : Pop.Operation) : Result (PopCertificate s root q) :=
  bindContract t q.name (popContract q) (finalized (if q.kind = .iter then intoOwner else dequeOwner)) (fun p proc => Pop.certify? p proc q)

def certifyPop (s : Supplied.Snapshot) (root : String) (q : Pop.Operation) :
    Result (PopCertificate s root q) := do inspectPop (← Supplied.certify s root) q


theorem PopCertificate.pop (c : PopCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (q.args r) r.mem true (q.output r) r.mem ∧
      (q.updated r).Valid ∧ (q.updated r).cap = r.deq.cap ∧ (q.updated r).len = r.deq.len-1 ∧
      (q.observed r = none ↔ r.deq.len = 0) :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),q.valid r,Ring.pop_cap ..,Ring.pop_len ..,q.no r⟩

variable {kind : Pop.Holder}

theorem PopCertificate.front (c : PopCertificate s root ⟨kind,.front⟩) (r : Request) :
    let op := Pop.Operation.mk kind .front
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (op.args r) r.mem true (op.output r) r.mem ∧
      op.observed r = r.deq.items.head? ∧ (op.updated r).items = r.deq.items.tail :=
  ⟨(c.pop r).1,rfl,Ring.pop_front _⟩

theorem PopCertificate.back (c : PopCertificate s root ⟨kind,.back⟩) (r : Request) :
    let op := Pop.Operation.mk kind .back
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (op.args r) r.mem true (op.output r) r.mem ∧
      op.observed r = r.deq.items.getLast? ∧ (op.updated r).items = r.deq.items.dropLast :=
  ⟨(c.pop r).1,rfl,Ring.pop_back _⟩

end ViveProofs.Libraries.WordDeque
