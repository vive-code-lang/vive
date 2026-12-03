-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Contiguous.Reader

/-! S-LIBRARY-041. The active words form a single run at the
    resulting head, including when the original ring was full. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def contiguousContract : Contract where
  parameters := [(.edit,collection.resource)]
  result := .result (named "Done") (named "Refused")

abbrev ContiguousCertificate (s : Supplied.Snapshot) (root : String) :=
  collection.Implementation s root contiguousContract Contiguous.Certificate

def inspectContiguous (t : Supplied.Translation s root) : Result (ContiguousCertificate s root) :=
  collection.inspect t "make_contiguous" contiguousContract Contiguous.certify?

def certifyContiguous (s : Supplied.Snapshot) (root := "make_contiguous") :
    Result (ContiguousCertificate s root) := do inspectContiguous (← Supplied.certify s root)


theorem ContiguousCertificate.linearizes (c : ContiguousCertificate s root) (r : Request) :
    let v := Contiguous.result r.deq
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (r.args false .zero) r.mem true
      (r.output .zero (some v.owner) (some 0)) r.mem ∧
    v.Valid ∧ v.head+v.len ≤ v.cap ∧ v.items = r.deq.items ∧ v.cap = r.deq.cap :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),Contiguous.contiguous r.valid⟩

end ViveProofs.Libraries.WordDeque
