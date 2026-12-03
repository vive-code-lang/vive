-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.RecordForms

namespace Vive.Core

instance (r : Record) : Decidable r.Form :=
  decidable_of_iff
    ((r.isHostOwned → r.cases.isEmpty) ∧ (r.isHostView → r.isHostOwned = false ∧ r.cases.isEmpty) ∧
     (r.reprC → r.isHostOwned = false ∧ r.cases.isEmpty))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.owned,h.view,h.foreign⟩⟩

end Vive.Core
