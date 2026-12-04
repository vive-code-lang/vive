-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Runs.Model

/-! A logical occupancy mask can be stored in individual flag bytes
or in ordered half-open intervals. Both forms interpret the same
physical indices of the reservation. -/
namespace Vive.C.Resources.Runs

open Metadata (Bytes Order)

def Stored (read : Nat → Interval) (j : Nat) (xs : List Interval) :=
  ∀ i r, xs[i]? = some r → read (j+i) = r

theorem Stored.head (h : Stored f j (r::rs)) : f j = r := h 0 _ rfl

theorem Stored.tail (h : Stored f j (r::rs)) : Stored f (j+1) rs := by
  intro i x eq
  rw [show j+1+i=j+(i+1) by omega]
  exact h (i+1) x eq

inductive Image where
  | flags (set : Nat → Bool)
  | runs (xs : List Interval)

def Image.live : Image → Nat → Bool
  | .flags set,i => set i
  | .runs rs,i => rs.any (·.contains i)

def Image.mask (image : Image) (cap : Nat) := (List.range cap).map image.live

inductive Encodes (order : Order) (cap : Nat) (bytes : Bytes) : Image → Prop where
  | flags {set : Nat → Bool} (tag : cap < 49 ∨ (bytes 0).toNat < 2) (bits : ∀ i<cap, (bytes i != 0) = set i) :
      Encodes order cap bytes (.flags set)
  | runs (room : 49 ≤ cap) (size_ : xs.length ≤ 3) (tag : (bytes 0).toNat = 2+xs.length)
      (payload : Stored (positions.read order bytes) 0 xs) (ordered : sorted xs) :
      Encodes order cap bytes (.runs xs)

theorem within (capacity : 49 ≤ cap) (three : count ≤ 3) (index : i < count) :
    1 ≤ positions.first.eval i ∧ positions.first.eval i+8 = positions.stop.eval i ∧
      positions.stop.eval i+8 ≤ cap := by
  simp only [positions,Offset.eval]
  omega

end Vive.C.Resources.Runs
