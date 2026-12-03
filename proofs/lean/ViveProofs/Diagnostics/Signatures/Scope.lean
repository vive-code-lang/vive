-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Signatures.Origin
import Vive.Core.SourceScope.Visibility

/-! Lexical name assignment changes the internal symbol and retains the entire original body. -/
namespace ViveProofs.Diagnostics.Signatures
open Vive.Core Check

theorem renamed (run : ProcedureScope.bind ps stable = .ok scope) : Links ps scope.procs := by
  rw [(ProcedureScope.bind_lexical run).ordered]
  intro out mem
  obtain ⟨d,source,rfl⟩ := List.mem_map.mp mem
  rw [ProcedureScope.installed_shape run source]
  exact .derived d source (.same ⟨rfl,rfl,rfl⟩ rfl)

end ViveProofs.Diagnostics.Signatures
