-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed.Memory

/-! Sequential scalar byte writes produce precisely the prefix of
    the update list for the packed field. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive.Core Reference Library.Bytes

def lane (l : ByteLayout) (value : UInt64) (i : Nat) := (value >>> (l.shiftAt i).toUInt64).toUInt8

def partialField (m : Memory) (v : ByteView) (i : Nat) (l : ByteLayout) (x : UInt64) (k : Nat) :=
  let blob := CopyBytes.writeBytes m.regions[v.region]! (v.start+i) (lane l x) k
  {m with regions := m.regions.set! v.region blob}

theorem noField (loc : v.region < m.regions.size) : partialField m v i l x 0 = m := by
  simp [partialField,CopyBytes.writeBytes,Array.setIfInBounds,loc,getElem!_pos m.regions v.region loc]

private theorem single (m : Memory) (v : ByteView) (i : Nat) (x : UInt8) :
    write m v i x = {m with regions := m.regions.set! v.region (m.regions[v.region]!.set! (v.start+i) x)} := by
  simp [write,RepeatedStores.writeField,ByteLayout.bytes,ByteLayout.shiftAt,CopyBytes.writeBytes]

theorem moreField (loc : v.region < m.regions.size) :
    write (partialField m v i l x k) v (i+k) (lane l x k) = partialField m v i l x (k+1) := by
  simp [single,partialField,CopyBytes.writeBytes,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
    loc,Array.setIfInBounds_setIfInBounds,Nat.add_assoc]

theorem fieldDone : partialField m v i l x l.bytes = RepeatedStores.writeField v m i x l := rfl

theorem partial_valid (loc : Interleaving.valid m v) (end_ : i+k ≤ v.length) :
    Interleaving.valid (partialField m v i l x k) v := by
  induction k with
  | zero => rw [noField loc.1]; assumption
  | succ k ih =>
    have hold := ih (by omega)
    rw [←moreField loc.1]
    exact (confined hold _ (by omega) _).valid hold

end ViveProofs.Renderer.Views.Mapping
