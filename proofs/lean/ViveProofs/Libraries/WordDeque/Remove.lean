-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Remove.Reader

/-! S-LIBRARY-040. Ordered removal shifts the vacancy to the nearer
    end and gives back the exact word that occupied the target. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def removeContract : Contract where
  parameters := [(.edit,collection.resource),(.value,named "Count")]
  result := .result (named "Value") (named "Empty")

abbrev RemoveCertificate (s : Supplied.Snapshot) (root : String) :=
  collection.Implementation s root removeContract Remove.Certificate

def inspectRemove (t : Supplied.Translation s root) : Result (RemoveCertificate s root) :=
  collection.inspect t "remove" removeContract Remove.certify?

def certifyRemove (s : Supplied.Snapshot) (root := "remove") :
    Result (RemoveCertificate s root) := do inspectRemove (← Supplied.certify s root)


theorem RemoveCertificate.remove (c : RemoveCertificate s root) (r : Request) :
    let v := Remove.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (Remove.units r)) (r.args false .one) r.mem true
      (r.output .one (some v.owner) r.deq.items[r.a.toNat]?) r.mem ∧ v.Valid ∧ v.cap = r.deq.cap :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),Remove.valid r⟩

theorem RemoveCertificate.ordered (c : RemoveCertificate s root) (r : Request) (hit : r.a.toNat < r.deq.len) :
    let v := Remove.result r
    let count := min r.a.toNat (r.deq.len-r.a.toNat-1)
    ResultAt c.entry r.policy (c.worker.worker.cost.bound count) (r.args false .one) r.mem true
      (r.output .one (some v.owner) (some (r.deq.get r.a.toNat))) r.mem ∧
      v.Valid ∧ v.cap = r.deq.cap ∧ v.items = r.deq.items.eraseIdx r.a.toNat ∧ v.len = r.deq.len-1 := by
  obtain ⟨run,valid,cap⟩ := c.remove r
  rw [Remove.count,Ring.get_eq hit] at run
  exact ⟨run,valid,cap,Remove.removed hit⟩

theorem RemoveCertificate.refusal (c : RemoveCertificate s root) (r : Request) (bad : ¬r.a.toNat < r.deq.len) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some r.deq.owner) none) r.mem := by
  have no : ¬Remove.active r := bad
  have zero : Remove.units r = 0 := by rw [Remove.count]; unfold Remove.remaining Remove.index; omega
  simpa [Remove.result,no,getElem?_neg r.deq.items r.a.toNat bad,zero,Library.Adapter.Cost.bound] using (c.remove r).1

end ViveProofs.Libraries.WordDeque
