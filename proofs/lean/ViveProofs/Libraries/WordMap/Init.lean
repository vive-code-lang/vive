-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Declaration
import Vive.Core.Reference.Library.WordMap.Init.Read

/-! S-LIBRARY-032. Exact initialization and allocation policy, including
    the minimum sufficient usable capacity and a zero reservation. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def constructor : Contract where
  parameters := [(.value,named "Count")]
  result := .result (named "Map") (named "Refused")

abbrev InitCertificate (s : Supplied.Snapshot) (root : String) := Implementation s root constructor Init.Certificate

def inspectInit (t : Supplied.Translation s root) : Result (InitCertificate s root) :=
  implement t "init" constructor Init.certify?

def certifyInit (s : Supplied.Snapshot) (root := "init") : Result (InitCertificate s root) := do
  inspectInit (← Supplied.certify s root)

/-- Initialization publishes precisely the owner or refusal selected by
    the capacity and allocation policy. Request.success proves minimality
    and the initial representation invariant. Request.refusal distinguishes
    layout exhaustion from allocator refusal. -/
theorem InitCertificate.init (c : InitCertificate s root) (r : Init.Request) :
    ResultAt c.entry r.policy c.worker.steps (Init.args r) r.memory true (Init.output r) r.final ∧
      (∀ t, r.result = some t → t.Valid ∧ t.len = 0 ∧ r.reserve.toNat ≤ t.capacity) := by
  refine ⟨c.entry.resultAt (c.worker.constructs r),fun t h => ?_⟩
  obtain ⟨_,valid,len,ge,_⟩ := Init.Request.success h
  exact ⟨valid,len,ge⟩

theorem InitCertificate.empty (c : InitCertificate s root) (r : Init.Request) (z : r.reserve = 0) :
    ResultAt c.entry r.policy c.worker.steps (Init.args r) r.memory true
      #[Library.word 0,some (Init.packed (some (Table.blank 0)))] r.memory := by
  obtain ⟨fresh,mem⟩ := r.zero z
  simpa [Init.output,z,fresh,mem] using (c.init r).1

end ViveProofs.Libraries.WordMap
