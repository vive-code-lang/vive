-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Into.Reader

/-! S-LIBRARY-030. Conversion transfers custody of the ring to an
    iterator. Disposal settles the remaining elements and backing. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def intoContract (q : Into.Operation) : Contract where
  parameters := match q with
    | .construct => [(.take,collection.resource)] | .len => [(.edit,named "IntoIter")] | .discard => [(.take,named "IntoIter")]
  result := match q with
    | .construct => .result (named "IntoIter") collection.resource
    | .len => .result (named "Count") (named "Refused")
    | .discard => .result (named "Done") (named "Done")

abbrev IntoCertificate (s : Supplied.Snapshot) (root : String) (q : Into.Operation) :=
  Bound s root (intoContract q) (finalized intoOwner) (fun p proc => Into.Certificate p proc q)

def inspectInto (t : Supplied.Translation s root) (q : Into.Operation) : Result (IntoCertificate s root q) :=
  bindContract t q.name (intoContract q) (finalized intoOwner) (fun p proc => Into.certify? p proc q)

def certifyInto (s : Supplied.Snapshot) (root : String) (q : Into.Operation) :
    Result (IntoCertificate s root q) := do inspectInto (← Supplied.certify s root) q


theorem IntoCertificate.iterate (c : IntoCertificate s root q) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.deq.len) (q.args r.deq) r.mem true
      (q.output r.deq) (q.final r) := c.entry.resultAt (c.worker.worker.executes r)

theorem IntoCertificate.transferred (c : IntoCertificate s root .construct) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.deq.len) #[some r.deq.owner,none] r.mem true
      #[none,some (.record [.word 0,Into.owned r.deq])] r.mem := c.iterate r

theorem IntoCertificate.discarded (c : IntoCertificate s root .discard) (r : Request) :
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.deq.len) #[some (Into.owned r.deq),none,none] r.mem true
      #[none,Library.word 0,Library.word 0] (r.deq.disposed r.mem) := c.iterate r

end ViveProofs.Libraries.WordDeque
