-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Route
import Vive.Core.Native.ViewC.Group.Occupancy

/-! Verify the C operand layout and logical values available to an
    in-place copy at the corresponding source test. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Relocate (Plan Check)
variable {p : Checked}

def cursorInputs (f : Member p texts) (pc : Nat) (c : C.Views.Relocate.Check f.worker t) :=
  occupiedSlot f pc c.view .bytes ∧ occupiedSlot f pc (c.index .laps) .word ∧
  occupiedSlot f pc (c.index .read) .word ∧ occupiedSlot f pc (c.index .write) .word
instance : Decidable (cursorInputs f pc c) := by unfold cursorInputs; infer_instance

def cursorSite (i : Nat) : Option Instr → Bool
  | some (.step (.cmp .eq (.reg j) _) ..) => i == j
  | _ => false

def availableCursors (f : Member p texts) (c : C.Views.Relocate.Check f.worker t) (i : Nat) :=
  ∀ pc ∈ List.range f.proc.code.size, cursorSite i f.proc.code[pc]? → cursorInputs f pc c
instance : Decidable (availableCursors f c i) := by unfold availableCursors; infer_instance

structure Relocation (f : Member p texts) (t : Plan) (i : Nat) where
  route : C.Views.Relocate.Check f.worker t
  supplies : availableCursors f route i

def relocation? (f : Member p texts) (t : Plan) (i : Nat) : Option (Relocation f t i) := do
  let route ← C.Views.Relocate.inspect f.worker t
  if got : availableCursors f route i then return ⟨route,got⟩
  none

structure FullCopy (f : Member p texts) (plan : C.Views.Relocate.Whole) (i : Nat) extends Relocation f plan.project i where
  sample : route.route.sample = plan.sample
  exit : route.route.exit = plan.exit

def fullCopy? (f : Member p texts) (plan : C.Views.Relocate.Whole) (i : Nat) : Option (FullCopy f plan i) := do
  let c ← relocation? f plan.project i
  if same : c.route.route.sample = plan.sample ∧ c.route.route.exit = plan.exit then return ⟨c,same.1,same.2⟩
  none

end Vive.Core.Native.ViewC.Group
