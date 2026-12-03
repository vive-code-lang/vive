-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Erase.Reader

/-! S-LIBRARY-028/039. Ordered removal and prefix disposal use a
    compaction cursor. The original capacity and allocator state survive. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def eraseContract (q : Erase.Operation) : Contract where
  parameters := [(.edit,collection.resource)] ++ if q = .clear then [] else [(.value,named "Count")]
  result := if q = .remove then .result (named "Value") (named "Empty") else .result (named "Done") (named "Refused")

abbrev EraseCertificate (s : Supplied.Snapshot) (root : String) (q : Erase.Operation) :=
  collection.Implementation s root (eraseContract q) (fun p proc => Erase.Certificate p proc q)

def inspectErase (t : Supplied.Translation s root) (q : Erase.Operation) : Result (EraseCertificate s root q) :=
  collection.inspect t q.name (eraseContract q) (fun p proc => Erase.certify? p proc q)

def certifyErase (s : Supplied.Snapshot) (root : String) (q : Erase.Operation) :
    Result (EraseCertificate s root q) := do inspectErase (← Supplied.certify s root) q


theorem EraseCertificate.erase (c : EraseCertificate s root q) (r : Request) :
    let v := q.updated r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (q.units r)) (r.args q.arity) r.mem true
      (r.output q.arity (some v) (q.ok r) (q.observe r)) r.mem ∧ v.Valid ∧ v.cap = r.vec.cap :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),q.retained r⟩

theorem EraseCertificate.ordered (c : EraseCertificate s root .remove) (r : Request) (ok : r.a.toNat < r.vec.len) :
    let v := Erase.Operation.remove.updated r
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (r.vec.len-(r.a.toNat+1))) (r.args .one) r.mem true
      (r.output .one (some v) true (r.vec.get r.a.toNat)) r.mem ∧
      v.Valid ∧ v.len = r.vec.len-1 ∧ v.cap = r.vec.cap ∧
      v.items.toList = r.vec.items.toList.take r.a.toNat ++ r.vec.items.toList.drop (r.a.toNat+1) := by
  obtain ⟨run,valid,cap⟩ := c.erase r
  obtain ⟨h,value,len,items⟩ := Erase.removed r ok
  rw [h,value] at run
  exact ⟨run,valid,len,cap,items⟩

theorem EraseCertificate.truncate (c : EraseCertificate s root .truncate) (r : Request) :
    let v := r.vec.front r.a.toNat
    ResultAt c.entry r.policy (c.worker.worker.cost.bound (r.vec.len-r.a.toNat)) (r.args .one) r.mem true
      (r.output .one (some v) true 0) r.mem ∧
      v.Valid ∧ v.items.toList = r.vec.items.toList.take r.a.toNat ∧ v.cap = r.vec.cap :=
  ⟨(c.erase r).1,r.valid.front _,rfl,rfl⟩

end ViveProofs.Libraries.WordVector
