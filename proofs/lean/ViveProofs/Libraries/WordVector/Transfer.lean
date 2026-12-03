-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Transfer.Reader

/-! S-LIBRARY-021/022/023. Splitting and appending use the same
    ordered loop, with capacity secured before the donor is opened. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def transferContract (q : Transfer.Operation) : Contract where
  parameters := [(.edit,collection.resource),if q = .append then (.edit,collection.resource) else (.value,named "Count")]
  result := .result (if q = .append then named "Done" else collection.resource) (named "Refused")

abbrev TransferCertificate (s : Supplied.Snapshot) (root : String) (q : Transfer.Operation) :=
  collection.Implementation s root (transferContract q) (fun p proc => Transfer.Certificate p proc q)

def inspectTransfer (t : Supplied.Translation s root) (q : Transfer.Operation) : Result (TransferCertificate s root q) :=
  collection.inspect t q.name (transferContract q) (fun p proc => Transfer.certify? p proc q)

def certifyTransfer (s : Supplied.Snapshot) (root : String) (q : Transfer.Operation) :
    Result (TransferCertificate s root q) := do inspectTransfer (← Supplied.certify s root) q


theorem TransferCertificate.transfer (c : TransferCertificate s root q) (r : Transfer.Request q) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.units) r.args r.mem true r.output r.final ∧
      r.remainder.Valid ∧ r.remainder.cap = r.source.cap :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),r.sourceValid⟩

theorem TransferCertificate.append (c : TransferCertificate s root .append) (r : Transfer.Request .append) (h : r.ok) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.units) r.args r.mem true
      #[some r.joined.owner,some (Buffer.empty r.source.cap).owner,Library.word 0,Library.word 0] r.final ∧
      r.joined.Valid ∧ r.joined.items.toList = r.dest.items.toList ++ r.source.items.toList := by
  obtain ⟨valid,empty,items⟩ := Transfer.Request.append h
  refine ⟨?_,valid,items⟩
  simpa [Transfer.Request.output,h,empty] using (c.transfer r).1

theorem TransferCertificate.refusal (c : TransferCertificate s root .append) (r : Transfer.Request .append) (h : r.ok = false) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.units) r.args r.mem true
      #[some r.dest.owner,some r.source.owner,Library.word 1,Library.word 0] r.final ∧ r.final.held = r.mem.held := by
  obtain ⟨dst,src,mem⟩ := Transfer.Request.append_refused h
  refine ⟨?_,mem⟩
  simpa [Transfer.Request.output,h,src,dst] using (c.transfer r).1

theorem TransferCertificate.splitOff (c : TransferCertificate s root .splitOff) (r : Transfer.Request .splitOff) (h : r.ok) :
    let i := r.index.toNat
    let xs := r.source.items.toList
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.units) r.args r.mem true
      #[some r.remainder.owner,Library.word r.index,some (Capacity.packed (some r.joined))] r.final ∧
      i ≤ r.source.len ∧ r.remainder.Valid ∧ r.joined.Valid ∧
      r.remainder.items.toList = xs.take i ∧ r.joined.items.toList = xs.drop i ∧
      r.remainder.cap = r.source.cap ∧ r.joined.cap = r.source.len-i := by
  obtain ⟨range,published,kept,valid,items,cap⟩ := Transfer.Request.splitOff h
  obtain ⟨run,ok,origin⟩ := c.transfer r
  refine ⟨?_,range,ok,valid,kept,items,origin,cap⟩
  simpa [Transfer.Request.output,published] using run

end ViveProofs.Libraries.WordVector
