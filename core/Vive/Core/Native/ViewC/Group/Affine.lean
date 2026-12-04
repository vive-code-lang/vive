-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Affine.Check
import Vive.Core.Native.ViewC.Group.Occupancy

/-! Each word and byte descriptor used by the affine preheader
    must be initialized at its actual source instruction. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Affine (Key Loop)

def suppliedKey (f : Member p texts) (pc : Nat) (x : C.Views.Affine.Key) :=
  match x.home f.worker.vars with
  | none => False
  | some i => occupiedSlot f pc i (match x with | .slot _ => .word | .length _ => .bytes)
instance : Decidable (suppliedKey f pc x) := by unfold suppliedKey; split <;> infer_instance

def suppliedGuard (f : Member p texts) (pc : Nat) (t : Loop) :=
  ∀ key ∈ Key.slot t.cursor :: t.toGuard.kept, suppliedKey f pc key
instance : Decidable (suppliedGuard f pc t) := by unfold suppliedGuard; infer_instance

structure AffineCheck (f : Member p texts) (pc : Nat) (t : Loop) where
  route : C.Views.Affine.Check (C.Views.Program.resolve texts) f.worker t
  supplies : suppliedGuard f pc t

def affineCheck? (f : Member p texts) (pc : Nat) (t : Loop) : Option (AffineCheck f pc t) := do
  if h : suppliedGuard f pc t then
    return ⟨← C.Views.Affine.check? (C.Views.Program.resolve texts) f.worker t,h⟩
  none

end Vive.Core.Native.ViewC.Group
