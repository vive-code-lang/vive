-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Anchor
import Vive.Core.Reference.Library.WordDeque.Acquire.Binding

/-! S-LIBRARY-030 and S-LOAN-003. The imported producer supplies its
    anchored role inside the successful match arm. This certificate
    identifies the live role before the scoped observer reads its length. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def opening (q : Acquire.Operation) (producer : Bool) : Contract where
  parameters := [(.view,collection.resource)] ++ if q = .range then [(.value,named "Count"),(.value,named "Count")] else []
  result := .result (named (if producer then "Iter" else "Count")) (named "Refused")

abbrev AcquireCertificate (s : Supplied.Snapshot) (root : String) (q : Acquire.Operation) :=
  Bound s root (opening q false) (anchored q.name (opening q true) true) (fun p proc => Acquire.Certificate p proc q)
def inspectAcquire (t : Supplied.Translation s root) (q : Acquire.Operation) : Result (AcquireCertificate s root q) :=
  bindContract t q.name (opening q false) (anchored q.name (opening q true) true) (fun p proc => Acquire.certify? p proc q)
def certifyAcquire (s : Supplied.Snapshot) (root : String) (q : Acquire.Operation) :
    Result (AcquireCertificate s root q) := do inspectAcquire (← Supplied.certify s root) q

/-- At the producer’s return, before the continuation executes, the
    temporary slot contains exactly the requested role on success or is
    vacant on refusal. The parent view remains in its incoming slot. -/
theorem AcquireCertificate.acquires (c : AcquireCertificate s root q) (r : Request) :
    let proc := c.entry.proc
    let graph := c.entry.graph
    let after := Acquire.resumed q proc c.worker.refusal r
    let start := Machine.frame proc (r.args true q.arity)
    let bound := c.worker.enterCost
    (∃ unused < bound, ∀ fuel, Machine.exec graph r.policy (bound+fuel) start [] r.mem =
      Machine.exec graph r.policy (unused+fuel) after [] r.mem) ∧
    after.slots[Acquire.roleSlot q]? = some (q.result r) ∧ after.slots[0]? = some (some r.deq.view) ∧
    ((q.role r).isSome ↔ q.valid r) ∧ (∀ w, q.role r = some w → w = q.window r ∧ w.Valid r.deq) := by
  obtain ⟨role_,view⟩ := Acquire.carries q c.entry.proc c.worker.refusal r
  exact ⟨c.worker.entered r,role_,view,Acquire.accepted q r,fun _ h => Acquire.Operation.inside h⟩

/-- The scoped caller reports exactly the granted window’s length or
    Err(0), preserving the view, scalar snapshots and all memory. -/
theorem AcquireCertificate.observes (c : AcquireCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy c.worker.observer.worker.cost.fixed (r.args true q.arity) r.mem true
      (r.output q.arity (some r.deq.view) (q.seen r)) r.mem := c.entry.resultAt (c.worker.observer.worker.executes r)

end ViveProofs.Libraries.WordDeque
