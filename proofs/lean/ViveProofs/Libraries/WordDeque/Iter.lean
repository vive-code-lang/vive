-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Anchor
import Vive.Core.Reference.Library.WordDeque.Iter.Reader

/-! S-LIBRARY-030 and S-LOAN-003. Each role step retains the precise
    parent view, the valid remaining window and the allocator state. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def iterContract (q : Iter.Operation) : Contract where
  parameters := [(.view,collection.resource),(.edit,named "Iter")]
  result := if q = .len then .result (named "Count") (named "Refused") else .result (named "Value") (named "Empty")

abbrev IterCertificate (s : Supplied.Snapshot) (root : String) (q : Iter.Operation) :=
  Bound s root (iterContract q) (anchored q.name (iterContract q) false) (fun p proc => Iter.Certificate p proc q)
def inspectIter (t : Supplied.Translation s root) (q : Iter.Operation) : Result (IterCertificate s root q) :=
  bindContract t q.name (iterContract q) (anchored q.name (iterContract q) false) (fun p proc => Iter.certify? p proc q)
def certifyIter (s : Supplied.Snapshot) (root : String) (q : Iter.Operation) :
    Result (IterCertificate s root q) := do inspectIter (← Supplied.certify s root) q

theorem IterCertificate.step (c : IterCertificate s root q) (r : Iter.Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true (q.output r) r.mem ∧
      (q.nextWindow r).Valid r.deq := ⟨c.entry.resultAt (c.worker.worker.executes r),q.valid r⟩

theorem IterCertificate.next (c : IterCertificate s root .next) (r : Iter.Request) :
    let ws := r.window.items r.deq
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true (Iter.Operation.next.output r) r.mem ∧
      Iter.Operation.next.observed r = ws.head? ∧ r.window.advance.items r.deq = ws.tail :=
  ⟨(c.step r).1,Iter.next r⟩

theorem IterCertificate.back (c : IterCertificate s root .back) (r : Iter.Request) :
    let ws := r.window.items r.deq
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true (Iter.Operation.back.output r) r.mem ∧
      Iter.Operation.back.observed r = ws.getLast? ∧ r.window.retreat.items r.deq = ws.dropLast :=
  ⟨(c.step r).1,Iter.back r⟩

end ViveProofs.Libraries.WordDeque
