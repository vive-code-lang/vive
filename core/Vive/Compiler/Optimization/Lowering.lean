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
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied (Inspect.declarations p) p root)
    (mode : Assumptions := .frame) :
    Except Failure (Certificate p l.graph root mode) :=
  validate p l.graph root frames (choices l) mode

/-- Find the weakest reply contract under which this graph validates. -/
def inspectLowering (p : Checked) (l : Native.Lowering) (root : String)
    (frames : Thunk (Frames p root) := Thunk.mk fun _ => Composition.certifySupplied (Inspect.declarations p) p root) :
    Except Failure ((mode : Assumptions) × Certificate p l.graph root mode) := do
  let picks := choices l
  if let .ok cert := validate p l.graph root frames picks then
    return ⟨.frame,cert⟩
  let workers ← checkProjection ⟨Inspect.declarations p,.byValue⟩ p l.graph root picks
  return ⟨.byValue,.projected ⟨workers,← frames.get⟩⟩

end Vive.Compiler.Optimization
