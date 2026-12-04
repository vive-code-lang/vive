-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Affine.Check
import Vive.C.Views.Affine.Recount
import Vive.Core.Native.ViewC.Group.Intervals
import Vive.Core.Native.ViewC.Group.Occupancy

/-! Each word and byte descriptor used by the affine preheader
    must be initialized at its actual source instruction. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Affine (Key Loop Limit)

def suppliedKey (f : Member p texts) (pc : Nat) (x : C.Views.Affine.Key) :=
  match x.home f.worker.vars with
  | none => False
  | some i => occupiedSlot f pc i (match x with | .slot _ => .word | .length _ => .bytes)
instance : Decidable (suppliedKey f pc x) := by unfold suppliedKey; split <;> infer_instance

def suppliedGuard (f : Member p texts) (pc : Nat) (t : Loop) :=
  ∀ key ∈ Key.slot t.cursor :: t.toGuard.kept, suppliedKey f pc key
instance : Decidable (suppliedGuard f pc t) := by unfold suppliedGuard; infer_instance

def referenced (f : Member p texts) (words : Incoming p root f.proc) (pc : Nat) (a b : Limit) :=
  a = b ∨ match a,b with
    | .number n,.slot v => (C.Views.word? f.worker.vars v).any (fun i =>
      decide (occupiedSlot f pc i .word) && branch words.rows pc .eq (.reg i) (.lit n) == some true) = true
    | _,_ => False
instance : Decidable (referenced f words pc a b) := by unfold referenced; split <;> infer_instance

structure AffineCheck (root : String) (f : Member p texts) (pc : Nat) (t : Loop) where
  limit : Limit
  inputs : Incoming p root f.proc
  refers : referenced f inputs pc t.count limit
  route : C.Views.Affine.Check (C.Views.Program.resolve texts) f.worker (t.recount limit)
  supplies : suppliedGuard f pc (t.recount limit)

def affineCheck? (root : String) (f : Member p texts) (pc : Nat) (t : Loop) : Option (AffineCheck root f pc t) := do
  let limit := C.Views.Affine.adjust t f.worker
  let plan := t.recount limit
  let words := incoming p root f.proc
  if h : referenced f words pc t.count limit ∧ suppliedGuard f pc plan then
    return ⟨limit,words,h.1,← C.Views.Affine.check? (C.Views.Program.resolve texts) f.worker plan,h.2⟩
  none

end Vive.Core.Native.ViewC.Group
