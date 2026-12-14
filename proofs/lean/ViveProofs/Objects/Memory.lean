-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.FrameOccupancy.Backing
import Vive.Core.Reference.ObjectCodec.Scalar

namespace ViveProofs.Objects


open Vive.Core Reference

/-- A pair of byte windows with the same contents. -/
def Agree (a : ByteArray) (x : Nat) (b : ByteArray) (y n : Nat) :=
  ∀ k, k < n → a[x+k]! = b[y+k]!

def Outside (a : ByteArray) (x n : Nat) (b : ByteArray) :=
  ∀ pos, pos < x ∨ x+n ≤ pos → b.data[pos]? = a.data[pos]?

def Apart (x n y k : Nat) := x+n ≤ y ∨ y+k ≤ x

theorem Agree.window (h : Agree a x b y n) (bound : i+k ≤ n) : Agree a (x+i) b (y+i) k := by
  intro j inside
  simpa only [Nat.add_assoc] using h (i+j) (by omega)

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

namespace Scalar

open ObjectCodec

theorem copied (found : readObject (.scalar t) a x = some v) (room : y + (ObjectShape.scalar t).layout.size ≤ b.size) :
    Agree (writeObject (.scalar t) b y v) y a x (ObjectShape.scalar t).layout.size ∧
    Outside b y (ObjectShape.scalar t).layout.size (writeObject (.scalar t) b y v) := by
  obtain ⟨raw,value,bytes⟩ := read_carrier found
  rw [write_scalar _ _ _ value.carrier]
  exact ⟨fun i hi => (spread_lane room hi).trans (bytes i hi),fun _ apart => CopyBytes.write_outside? b _ apart⟩

theorem law (t : Ty) : Law (.scalar t) := by
  have same {a x b y} (h : Agree a x b y (ObjectShape.scalar t).layout.size) :
      readObject (.scalar t) a x = readObject (.scalar t) b y := by
    rw [read_scalar,read_scalar]
    exact congrArg (decode t) (word_eq _ _ _ h)
  refine ⟨same,?_⟩
  intro a x b y v found fit
  obtain ⟨bits,untouched⟩ := copied found fit
  exact ⟨(same bits).trans found,untouched⟩

end Scalar

end ViveProofs.Objects
