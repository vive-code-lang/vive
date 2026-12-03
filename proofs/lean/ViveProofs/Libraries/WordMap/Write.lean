-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Declaration
import Vive.Core.Reference.Library.WordMap.Write.Read

/-! S-LIBRARY-032 and S-LIBRARY-034. Insertion and replacement
    keep the original key and value snapshots on every outcome. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def writeContract (q : Write.Operation) : Contract where
  parameters := [(.edit,named "Map"),(.value,named "Key"),(.value,named "Value")]
  result := .result (named (if q = .insert then "Inserted" else "Done")) (named "Refused")

abbrev WriteCertificate (s : Supplied.Snapshot) (root : String) (q : Write.Operation) :=
  Implementation s root (writeContract q) (fun p proc => Write.Certificate p proc q)

def inspectWrite (t : Supplied.Translation s root) (q : Write.Operation) : Result (WriteCertificate s root q) :=
  implement t q.name (writeContract q) fun p proc => Write.certify? p proc q

def certifyWrite (s : Supplied.Snapshot) (root : String) (q : Write.Operation) : Result (WriteCertificate s root q) := do
  inspectWrite (← Supplied.certify s root) q

/-- Inserting a fresh key increases the count by one. All other pairs
    survive, including through a resize. Both exits retain the caller's
    key and value. Refusal retains the exact map. -/
theorem WriteCertificate.write (c : WriteCertificate s root q) (r : Write.Request) :
    ResultAt c.entry r.policy (c.worker.cost.bound r.units) r.args r.mem true (r.output q) r.allocation.mem ∧
      r.Guarantee q :=
  ⟨c.entry.resultAt (c.worker.writes r),r.guarantee q⟩

/-- A duplicate insert reports zero and leaves the entire owner intact. -/
theorem WriteCertificate.duplicate (c : WriteCertificate s root .insert) (r : Write.Request) (hit : r.found) :
    ResultAt c.entry r.policy (c.worker.cost.bound r.units) r.args r.mem true
      #[some r.table.owner,Library.word r.key,Library.word r.value,Library.word 0,Library.word 0] r.mem := by
  simpa [Write.Request.output,(r.before hit).1,Write.Request.payload,Write.Request.inserted,hit,r.local_ (.inl hit)]
    using (c.write r).1

/-- An upsert on an existing key keeps its position and updates the
    value in place. It succeeds under every allocator policy. -/
theorem WriteCertificate.replace (c : WriteCertificate s root .upsert) (r : Write.Request) (hit : r.found) :
    ResultAt c.entry r.policy (c.worker.cost.bound r.units) r.args r.mem true
      #[some (r.table.add r.item).owner,Library.word r.key,Library.word r.value,Library.word 0,Library.word 0] r.mem := by
  simpa [Write.Request.output,(r.before hit).2.1,Write.Request.payload,r.local_ (.inl hit)] using (c.write r).1

end ViveProofs.Libraries.WordMap
