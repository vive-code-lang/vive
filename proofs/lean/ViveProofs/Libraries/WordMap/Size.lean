-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Declaration
import Vive.Core.Reference.Library.WordMap.Size.Read

/-! S-LIBRARY-036. Public reserve and shrink preserve the exact set of
    key/value pairs. Only a successful resize can change the capacity. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def sizeContract (q : Size.Operation) : Contract where
  parameters := [(.edit,named "Map")] ++ if q = .fit then [] else [(.value,named "Count")]
  result := .result (named "Done") (named "Refused")

abbrev SizeCertificate (s : Supplied.Snapshot) (root : String) (q : Size.Operation) :=
  Implementation s root (sizeContract q) (fun p proc => Size.Certificate p proc q)

def inspectSize (t : Supplied.Translation s root) (q : Size.Operation) : Result (SizeCertificate s root q) :=
  implement t q.name (sizeContract q) fun p proc => Size.certify? p proc q

def certifySize (s : Supplied.Snapshot) (root : String) (q : Size.Operation) : Result (SizeCertificate s root q) := do
  inspectSize (← Supplied.certify s root) q

/-- Both the source and the selected runner terminate with the exact map,
    scalar snapshot, tag, payload and allocation accounting. The table
    invariant and every lookup survive both outcomes. A refused resize
    returns the original owner. A successful request supplies the least
    eligible width, except when shrink's floor is at or above current capacity,
    in which case the map is retained. -/
theorem SizeCertificate.manage (c : SizeCertificate s root q) (r : Size.Request q) :
    ResultAt c.entry r.policy (c.worker.cost.bound r.units) r.args r.mem true r.output r.outcome.mem ∧ r.Guarantee :=
  ⟨c.entry.resultAt (c.worker.manages r),r.guarantee⟩

theorem SizeCertificate.overflow (c : SizeCertificate s root .reserve) (r : Size.Request .reserve)
    (large : 2^64 ≤ r.table.len + r.argument.toNat) :
    ResultAt c.entry r.policy (c.worker.cost.bound r.units) r.args r.mem true
      #[some r.table.owner,Library.word r.argument,Library.word 1,Library.word 0] r.mem := by
  simpa [Size.Request.output,r.overflow large] using (c.manage r).1

theorem SizeCertificate.empty (c : SizeCertificate s root .fit) (r : Size.Request .fit) (empty : r.table.len = 0) :
    ResultAt c.entry r.policy (c.worker.cost.bound r.units) r.args r.mem true
      #[some (Table.blank 0).owner,Library.word 0,Library.word 0] (r.table.disposed r.mem) := by
  simpa [Size.Request.output,r.fit_empty empty] using (c.manage r).1

end ViveProofs.Libraries.WordMap
