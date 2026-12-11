-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotType
import Vive.Core.ValueInputs
import Vive.Core.Check.SlotDeclarations

namespace Vive.Core.Check

/-- A private input or staged result may change a formal's visible name.
    All working names must be unique and a declared loan must still
    designate its original slot. This also covers reified declarations. -/
def checkWorkingNames (d : Proc) : Result Unit := do
  if d.valueInputs.isEmpty && d.stagedResults.isEmpty then return
  unless ValueInputs.validStaging d do
    throw "staged result conflicts with a retained value parameter"
  let working := ValueInputs.workingNames d
  Identifier.distinct "slot name in procedure body" working
  let roots := d.slots.flatMap Slot.roots
  if roots.isEmpty then return
  let declared := d.slots.map (·.name)
  roots.forM fun parent => do
    unless working.idxOf parent == declared.idxOf parent do
      throw s!"private binding redirects loan origin '{parent}'"

/-- Check declarations introduced while resolving a body. Existing slots
    are in scope for name and origin lookup. -/
def checkIssued (p : Program) (d : Proc) (added : List Slot) : Result Unit := do
  if added.isEmpty then return
  Identifier.distinct "slot name" (d.slots.map (·.name))
  checkWorkingNames d
  let find := findDecl? p.records Record.name
  checkPositions find d added
  checkInitialLocals find d added
  added.forM fun s => (checkSlotType p d.params s.ty).mapError fun why => s!"generated slot '{s.name}': {why}"

end Vive.Core.Check
