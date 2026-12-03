-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Rotate.Reader

/-! S-LIBRARY-041. A full deque needs only a head change. A sparse
    deque moves the shorter side across the vacancy. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def rotateContract (_ : Rotate.Operation) : Contract where
  parameters := [(.edit,collection.resource),(.value,named "Count")]
  result := .result (named "Done") (named "Refused")

abbrev RotateCertificate (s : Supplied.Snapshot) (root : String) (q : Rotate.Operation) :=
  collection.Implementation s root (rotateContract q) (fun p proc => Rotate.Certificate p proc q)

def inspectRotate (t : Supplied.Translation s root) (q : Rotate.Operation) : Result (RotateCertificate s root q) :=
  collection.inspect t q.name (rotateContract q) (fun p proc => Rotate.certify? p proc q)

def certifyRotate (s : Supplied.Snapshot) (root : String) (q : Rotate.Operation) :
    Result (RotateCertificate s root q) := do inspectRotate (← Supplied.certify s root) q


theorem RotateCertificate.rotates (c : RotateCertificate s root q) (r : Request) :
    let v := q.result r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.work r)) (r.args false .one) r.mem true
      (r.output .one (some v.owner) (if Rotate.enabled r then some 0 else none)) r.mem ∧
    v.Valid ∧ v.cap = r.deq.cap ∧ v.len = r.deq.len ∧
      (if Rotate.enabled r then v.items = q.list r.deq.items r.a.toNat else v = r.deq) :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),q.properties r⟩

theorem RotateCertificate.full (c : RotateCertificate s root q) (r : Request) (h : r.deq.cap = r.deq.len) :
    let v := q.result r
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .one) r.mem true
      (r.output .one (some v.owner) (if Rotate.enabled r then some 0 else none)) r.mem ∧
    v.image.storage = r.deq.image.storage :=
  ⟨by simpa [q.cost,h,Library.Adapter.Cost.bound] using (c.rotates r).1,q.full r h⟩

end ViveProofs.Libraries.WordDeque
