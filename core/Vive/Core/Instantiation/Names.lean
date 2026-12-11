-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Associations
import Vive.Core.IR.ProcInstance

namespace Vive.Core

/-- Preserve discovery order for diagnostic clients and first-match lookup
    when translating calls, callbacks and additional roots. -/
structure InstanceNames where
  entries : List (ProcInstance × String)
  index : Analysis.Associations ProcInstance String
  first : ∀ i, index.lookup i = entries.lookup i

def InstanceNames.build (entries : List (ProcInstance × String)) : InstanceNames :=
  ⟨entries, .ofList entries, fun _ => rfl⟩

abbrev InstanceNames.lookup (names : InstanceNames) (i : ProcInstance) := names.entries.lookup i

theorem InstanceNames.lookup_build (entries) (i) :
    (InstanceNames.build entries).lookup i = entries.lookup i := rfl

@[inline] private def InstanceNames.indexed (names : InstanceNames) (i : ProcInstance) := names.index.lookup i

@[csimp] private theorem InstanceNames.lookup_eq : InstanceNames.lookup = InstanceNames.indexed :=
  funext fun names => funext fun i => (names.first i).symm

end Vive.Core
