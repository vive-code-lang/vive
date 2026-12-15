-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Lookup.Single.Run

/-! Tie the three tables found in the checked worker to the image
    selected from the original lexical keys. -/
namespace ViveProofs.Codes.Lookup.Single
open Vive.Core Reference
open Vive.Surface.Frame.CodeLookup.Packing (Item)

abbrev Built := Vive.Surface.Frame.CodeLookup.Single.Image

def Columns (t : Layout p byLength) (b : Built) :=
  t.selectors.words = b.selectors.map Nat.toUInt64 ∧
  t.rows.words = b.rows.map Nat.toUInt64 ∧
    t.names.words = b.foldBytes (fun data key => data.push key.toUInt64) #[]

instance : Decidable (Columns t b) := by unfold Columns; infer_instance

structure Form (p : Checked) (q : CheckedProc) (keys : Array Item) (image : Built) where
  kernel : Kernel p q image.shape.byLength
  exact_ : Columns kernel.toLayout image
  admissible : Producer.Admissible keys
  capacity : Producer.Capacity keys
  agrees : kernel.toLayout.agrees keys

def form? [DecidableEq Instr] (p : Checked) (q : CheckedProc) (keys : Array Item) (image : Built) :
    Option (Form p q keys image) := do
  let k ← kernel? p q image.shape
  if h : Columns k.toLayout image ∧ Producer.Admissible keys ∧ Producer.Capacity keys ∧ k.toLayout.agrees keys then
    return ⟨k,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  none

theorem Form.run (f : Form p q keys image) (a : Input) :
    Returns p q a (query (Producer.generated keys) a.data) := by
  rw [←Layout.equiv f.agrees (Literals.resultFor f.admissible f.capacity a.data)]
  exact f.kernel.run a

end ViveProofs.Codes.Lookup.Single
