-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordSet.Declaration
import Vive.Core.Reference.Library.WordSet.Init.Reader

/-! Allocate an empty set at the minimum legal width, or
    return Refused(0) after the exact failed request. -/
namespace ViveProofs.Libraries.WordSet
open Vive.Core Reference Library.WordSet
variable {s : Supplied.Snapshot}

def initContract : Contract := ⟨[(.value,named "Count")],.result collection.resource (named "Refused")⟩
abbrev InitCertificate (s : Supplied.Snapshot) (root : String) := Bound s root initContract domains Init.Certificate
def inspectInit (t : Supplied.Translation s root) : Result (InitCertificate s root) :=
  bindContract t "std.hashset.init" initContract domains Init.certify?
def certifyInit (s : Supplied.Snapshot) (root := "init") := Supplied.certify s root >>= inspectInit

theorem InitCertificate.result (c : InitCertificate s root) (r : Init.Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true r.output r.final ∧
    r.final.held=r.mem.held+(if r.ok then 4*r.cap else 0) :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),r.held⟩

theorem InitCertificate.made (c : InitCertificate s root) (r : Init.Request) (ok : r.ok) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true
      #[Library.word r.need,some (.record [.word 0,r.table.owner])] r.final ∧
    r.table.Valid ∧ r.table.items=[] ∧ Growth.legal r.cap ∧ r.need.toNat≤r.cap ∧
    (∀ n, Growth.legal n → n≤limit → r.need.toNat≤n → r.cap≤n) := by
  have h := (c.result r).1
  rw [Init.Request.output,Init.Request.value,if_pos ok] at h
  exact ⟨h,r.enough ok⟩

theorem InitCertificate.oversize (c : InitCertificate s root) (r : Init.Request) (big : 2^62<r.need.toNat) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed r.args r.mem true
      #[Library.word r.need,some (.record [.word 1,.word 0])] r.mem := by
  have h := (c.result r).1
  obtain ⟨no,same⟩ := r.large big
  rw [Init.Request.output,Init.Request.value,no,same] at h; exact h

end ViveProofs.Libraries.WordSet
