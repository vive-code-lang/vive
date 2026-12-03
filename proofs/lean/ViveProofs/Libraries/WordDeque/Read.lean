-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Read.Reader

/-! S-LIBRARY-029/030. A read observes the deque in logical order,
    including when it crosses the physical wrap. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def readContract (q : Read.Query) : Contract where
  parameters := [(if q.shared then .view else .take,collection.resource)] ++
    if q = .get then [(.value,named "Count")] else []
  result := match q with
    | .get => .result (named "Value") (named "Empty")
    | .release => .result (named "Done") (named "Done")
    | _ => .result (named "Count") (named "Refused")

abbrev ReadCertificate (s : Supplied.Snapshot) (root : String) (q : Read.Query) :=
  collection.Implementation s root (readContract q) (fun p proc => Read.Certificate p proc q)

def inspectRead (t : Supplied.Translation s root) (q : Read.Query) : Result (ReadCertificate s root q) :=
  collection.inspect t q.name (readContract q) (fun p proc => Read.certify? p proc q)

def certifyRead (s : Supplied.Snapshot) (root : String) (q : Read.Query) :
    Result (ReadCertificate s root q) := do inspectRead (← Supplied.certify s root) q


theorem ReadCertificate.read (c : ReadCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args q.shared q.arity) r.mem true
      (r.output q.arity (q.owner r) (q.value r)) (q.final r) := c.entry.resultAt (c.worker.worker.executes r)

theorem ReadCertificate.get (c : ReadCertificate s root .get) (r : Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args true .one) r.mem true
      (r.output .one (some r.deq.view) r.deq.items[r.a.toNat]?) r.mem := c.read r

end ViveProofs.Libraries.WordDeque
