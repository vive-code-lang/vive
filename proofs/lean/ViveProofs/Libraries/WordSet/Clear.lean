-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordSet.Declaration
import Vive.Core.Reference.Library.WordSet.Clear.Reader

/-! Clear removes every member and retains a valid empty
    set with its original capacity and allocation state. -/
namespace ViveProofs.Libraries.WordSet
open Vive.Core Reference Library.WordSet
variable {s : Supplied.Snapshot}

def clearContract : Contract := ⟨[(.edit,collection.resource)],.result (named "Done") (named "Refused")⟩
abbrev ClearCertificate (s : Supplied.Snapshot) (root : String) := Bound s root clearContract domains Clear.Certificate
def inspectClear (t : Supplied.Translation s root) : Result (ClearCertificate s root) :=
  bindContract t "std.hashset.clear" clearContract domains Clear.certify?
def certifyClear (s : Supplied.Snapshot) (root := "clear") := Supplied.certify s root >>= inspectClear

theorem ClearCertificate.cleared (c : ClearCertificate s root) (r : Request) :
    let t := Clear.table r.t
    ResultAt c.entry r.policy (c.worker.worker.cost.bound r.t.cap) (Clear.args r.t) r.mem true (Clear.output r.t) r.mem ∧
      t.Valid ∧ t.items=[] ∧ t.cap=r.t.cap ∧ t.dir.id=r.t.dir.id :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),Clear.valid r.t r.valid,rfl,rfl,rfl⟩

end ViveProofs.Libraries.WordSet
