-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordMap.Declaration
import Vive.Core.Reference.Library.WordMap.Clear.Read

/-! S-LIBRARY-037. Clearing a map returns the owner with every slot
    vacant and its original usable capacity. -/
namespace ViveProofs.Libraries.WordMap
open Vive.Core Reference Library.WordMap

def clearContract : Contract where
  parameters := [(.edit,named "Map")]
  result := .result (named "Done") (named "Refused")

abbrev ClearCertificate (s : Supplied.Snapshot) (root : String) := Implementation s root clearContract Clear.Certificate

def inspectClear (t : Supplied.Translation s root) : Result (ClearCertificate s root) :=
  implement t "clear" clearContract Clear.certify?

def certifyClear (s : Supplied.Snapshot) (root := "clear") : Result (ClearCertificate s root) := do
  inspectClear (← Supplied.certify s root)

/-- The map keeps its storage capacity, and the entire memory state
    (including allocation accounting) is the same after the call. -/
theorem ClearCertificate.clear (c : ClearCertificate s root) (t : Table) (layout : Layout t.width) :
    let next := Table.blank t.width
    ResultAt c.entry policy (c.worker.cost.bound t.len) (Clear.args t) m true (Clear.output t) m ∧
      next.Valid ∧ next.len = 0 ∧ next.capacity = t.capacity ∧ ∀ k, next.get k = none := by
  refine ⟨c.entry.resultAt (c.worker.clears t layout.fits policy m),Table.blank_valid layout,?_⟩
  simp [Table.capacity]

end ViveProofs.Libraries.WordMap
