-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization
import Vive.Core.Native.Emitter

namespace Vive.Compiler.Optimization
open Core Reference.FrameOccupancy

/-- Recover the selected source and input tuple from each prepared worker.
The graph checker discharges the tuple at all reached callers. -/
def choices (l : Native.Lowering) : List Worker :=
  l.workerFrames.filterMap fun w => w.callContext.map fun c => ⟨c.source,w.proc.decl.name,c.arguments⟩

def validateLowering (p : Checked) (l : Native.Lowering) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied (Inspect.declarations p) p root) :
    Except Failure (Certificate p l.graph root) :=
  validate p l.graph root frames (choices l)

end Vive.Compiler.Optimization
