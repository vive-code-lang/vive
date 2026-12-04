-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Rectangle.Check
import Vive.Core.Native.ViewC.Group.Affine

/-! Check the word and view operands supplied to the parsed
    rectangular dispatch at the current source instruction. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Rectangle (Plan Port)

def suppliedPort (f : Member p texts) (pc : Nat) (write : Bool) (port : Option Port) :=
  port.all fun a => (C.Views.view? f.worker.vars a.view write).any (fun k => decide (occupiedSlot f pc k .bytes))

def rectangular (f : Member p texts) (pc : Nat) (plan : C.Views.Rectangle.Plan) :=
  suppliedKey f pc (.slot plan.outer) ∧ suppliedKey f pc (.slot plan.rows) ∧ suppliedKey f pc (.slot plan.cols) ∧
  suppliedPort f pc false plan.input ∧ suppliedPort f pc true plan.output
instance : Decidable (rectangular f pc plan) := by unfold rectangular; infer_instance

structure RectangleCheck (f : Member p texts) (pc : Nat) (t : C.Views.Rectangle.Plan) where
  route : C.Views.Rectangle.Check (C.Views.Program.resolve texts) f.worker t
  supplies : rectangular f pc t

def rectangleCheck? (f : Member p texts) (pc : Nat) (t : C.Views.Rectangle.Plan) : Option (RectangleCheck f pc t) := do
  if h : rectangular f pc t then return ⟨← C.Views.Rectangle.check? (C.Views.Program.resolve texts) f.worker t,h⟩
  none

end Vive.Core.Native.ViewC.Group
