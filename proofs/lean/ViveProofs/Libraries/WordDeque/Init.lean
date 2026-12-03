-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordDeque.Declaration
import Vive.Core.Reference.Library.WordDeque.Init.Reader

/-! S-LIBRARY-030. Construct the empty ring with the least sufficient
    power-of-two capacity and the exact policy-dependent result. -/
namespace ViveProofs.Libraries.WordDeque
open Vive.Core Reference Library.WordDeque

def initContract : Contract where
  parameters := [(.value,named "Count")]
  result := .result collection.resource (named "Refused")

abbrev InitCertificate (s : Supplied.Snapshot) (root : String) :=
  collection.Implementation s root initContract Init.Certificate

def inspectInit (t : Supplied.Translation s root) : Result (InitCertificate s root) :=
  collection.inspect t "init" initContract Init.certify?

def certifyInit (s : Supplied.Snapshot) (root := "init") :
    Result (InitCertificate s root) := do inspectInit (← Supplied.certify s root)


theorem InitCertificate.init (c : InitCertificate s root) (r : Init.Request) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (Init.args r) r.mem true (Init.output r) r.final ∧
      (∀ v, r.result = some v → v = Ring.empty v.cap ∧ v.Valid ∧ r.capacity.toNat ≤ v.cap ∧ Init.legal v.cap ∧
        ∀ cap, Init.legal cap → r.capacity.toNat ≤ cap → v.cap ≤ cap) :=
  ⟨c.entry.resultAt (c.worker.worker.executes r),fun _ h => Init.Request.success h⟩

theorem InitCertificate.oversize (c : InitCertificate s root) (r : Init.Request) (h : 2^63 < r.capacity.toNat) :
    ResultAt c.entry r.policy c.worker.worker.cost.fixed (Init.args r) r.mem true
      #[Library.word r.capacity,some (Init.packed none)] r.mem := by
  obtain ⟨no,mem⟩ := r.oversize h
  simpa [Init.output,no,mem] using (c.init r).1

end ViveProofs.Libraries.WordDeque
