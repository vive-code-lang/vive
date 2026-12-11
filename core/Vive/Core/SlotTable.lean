-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace Vive.Core

/-- Indexed declaration in the exact frame order of a checked worker.
    Analyses can share the array without trusting a caller-supplied layout. -/
abbrev SlotTable (p : CheckedProc) := {slots : Array Slot // slots = p.decl.slots.toArray}

def CheckedProc.slotTable (p : CheckedProc) : SlotTable p := ⟨p.decl.slots.toArray,rfl⟩

end Vive.Core
