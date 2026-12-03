-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Rebase

/-! A private increment invalidates equations that read its old
    value. Its affine equation gains the actual increment, and
    independent equations pass through the assignment. -/
namespace Vive.C.Scalar.Motion

def Need.clear (n : Need) (a : Address) (key : Place) : Need :=
  let other := fun p => a key != a p
  ⟨n.inputs.filter other,n.saved.filter (fun m => m.cells.all other)⟩

def Need.after (n : Need) (a : Address) (f : Linear) (delta : UInt64) :=
  (n.clear a f.key).add (f.advance delta).memo

abbrev CanAdvance (keys : List Place) (a : Address) (n : Need) (f : Linear) :=
  f.memo ∈ n.saved ∧ f.key ∈ keys ∧ a f.key ≠ a f.base

inductive Update (keys : List Place) (a : Address) (n : Need) : Action → Need → Prop where
  | capture (m : Memo) (ok : CanAdd keys a n m) : Update keys a n m.assign (n.add m)
  | advance (f : Linear) (delta : UInt64) (ok : CanAdvance keys a n f) :
      Update keys a n (bump f.key delta) (n.after a f delta)

private def inc? (keys : List Place) (a : Address) (n : Need) (key : Place) (act : Action) :
    Option {next // Update keys a n act next} := do
  let f ← Linear.read? (← n.saved.find? (·.key == key))
  let d ← amount? act
  if proof : bump f.key d = act ∧ CanAdvance keys a n f then
    return ⟨n.after a f d,proof.1 ▸ Update.advance f d proof.2⟩
  none

def Update.check (keys : List Place) (a : Address) (n : Need) : (act : Action) → Option {next // Update keys a n act next}
  | .assign (.outer key) e => do
    let m : Memo := ⟨key,e,(← Formula.read e).down⟩
    if ok : CanAdd keys a n m then return ⟨_,.capture m ok⟩
    inc? keys a n key (.assign (.outer key) e)
  | _ => none

end Vive.C.Scalar.Motion
