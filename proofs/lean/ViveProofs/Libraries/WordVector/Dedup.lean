-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordVector.Declaration
import Vive.Core.Reference.Library.WordVector.Dedup.Reader

/-! VC-007. The concrete word vector collapses each run of adjacent
    equals, preserving the order, capacity, owner and allocation state. -/
namespace ViveProofs.Libraries.WordVector
open Vive.Core Reference Library.WordVector

def dedupContract : Contract where
  parameters := [(.edit,collection.resource)]
  result := .result (named "Done") (named "Refused")

abbrev DedupCertificate (s : Supplied.Snapshot) (root : String) :=
  collection.Implementation s root dedupContract Dedup.Certificate

def inspectDedup (t : Supplied.Translation s root) : Result (DedupCertificate s root) :=
  collection.inspect t "dedup" dedupContract Dedup.certify?

def certifyDedup (s : Supplied.Snapshot) (root := "dedup") :
    Result (DedupCertificate s root) := do inspectDedup (← Supplied.certify s root)


theorem DedupCertificate.dedup (c : DedupCertificate s root) (r : Request) :
    let v := Dedup.result r.vec
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.vec.len) (r.args .zero) r.mem true
      (r.output .zero (some v) true 0) r.mem ∧
      v.Valid ∧ v.cap = r.vec.cap ∧ v.items.toList = r.vec.items.toList.eraseReps :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),Dedup.valid _ r.valid,rfl,Dedup.contents _⟩

end ViveProofs.Libraries.WordVector
