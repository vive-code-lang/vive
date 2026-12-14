-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.FrameOccupancy.Backing

namespace ViveProofs.Objects


open Vive.Core Reference

/-- A pair of byte windows with the same contents. -/
def Agree (a : ByteArray) (x : Nat) (b : ByteArray) (y n : Nat) :=
  ∀ k, k < n → a[x+k]! = b[y+k]!

def Outside (a : ByteArray) (x n : Nat) (b : ByteArray) :=
  ∀ pos, pos < x ∨ x+n ≤ pos → b.data[pos]? = a.data[pos]?

def Apart (x n y k : Nat) := x+n ≤ y ∨ y+k ≤ x

theorem Outside.window (h : Outside a x n b) (apart : Apart x n y k) : Agree b y a y k := by
  intro i hi
  rw [Library.Bytes.data_read,Library.Bytes.data_read,Array.getElem!_eq_getD,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,h (y+i)]
  unfold Apart at apart
  omega

/-- A well-formed object reads only within its own extent. Any value
    successfully read can be stored into a sufficiently large destination
    and read back there, preserving the bytes outside the destination. -/
structure Law (shape : ObjectShape) : Prop where
  localRead : ∀ {a x b y}, Agree a x b y shape.layout.size → readObject shape a x = readObject shape b y
  copy : ∀ {a x b y v}, readObject shape a x = some v → y+shape.layout.size ≤ b.size →
    readObject shape (writeObject shape b y v) y = some v ∧ Outside b y shape.layout.size (writeObject shape b y v)

end ViveProofs.Objects
