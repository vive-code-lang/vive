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
  if let .ok aligned := align p l.graph root then return ⟨.frame,.exact aligned⟩
  let modes := if providerFree p then [Assumptions.frame,.unrestricted] else [.unrestricted,.frame]
  for mode in modes do
    if let .ok cert := projectWith p l.graph root frames picks mode then return ⟨mode,cert⟩
  return ⟨.byValue,← projectWith p l.graph root frames picks .byValue⟩

end Vive.Compiler.Optimization
