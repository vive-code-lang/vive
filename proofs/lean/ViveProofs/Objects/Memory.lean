-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.FrameOccupancy.Backing
import ViveProofs.Objects.Encoding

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

private theorem gather_eq (h : Agree a x b y n) : gather n a x = gather n b y := by
  have fold (is : List Nat) (w : UInt64) (inside : ∀ k ∈ is, k < n) :
      (forIn is w (fun k bits => pure (.yield (bits ||| (a[x+k]!.toUInt64 <<< (8*k).toUInt64)))) : Id UInt64) =
      (forIn is w (fun k bits => pure (.yield (bits ||| (b[y+k]!.toUInt64 <<< (8*k).toUInt64)))) : Id UInt64) := by
    induction is generalizing w with
    | nil => rfl
    | cons k is ih =>
      rw [List.forIn_cons,List.forIn_cons,h k (inside _ (.head _))]
      exact ih _ (fun j hj => inside j (.tail _ hj))
  unfold gather
  dsimp only [Id.run,bind,pure]
  rw [Std.Range.forIn_eq_forIn_range',Std.Range.forIn_eq_forIn_range']
  exact fold _ _ (by intro i hi; simpa [List.mem_range'] using hi)

private theorem writes (b : ByteArray) (y n : Nat) (f : Nat → UInt8) (room : y+n ≤ b.size) :
    let dest := CopyBytes.writeBytes b y f n
    dest.size = b.size ∧ (∀ k < n, dest.data[y+k]? = some (f k)) ∧ Outside b y n dest := by
  induction n with
  | zero => exact ⟨rfl,by intro k h; omega,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨sz,inside,outside⟩ := ih (by omega)
    have enough : y+n < (CopyBytes.writeBytes b y f n).data.size := by
      change y+n < (CopyBytes.writeBytes b y f n).size
      omega
    refine ⟨?_,?_,?_⟩
    · simpa [CopyBytes.writeBytes,ByteArray.set!,ByteArray.size,Array.set!_eq_setIfInBounds] using sz
    · intro k hk
      by_cases last : k = n
      · subst k
        simp [CopyBytes.writeBytes,ByteArray.set!,Array.set!_eq_setIfInBounds,enough]
      · simp [CopyBytes.writeBytes,ByteArray.set!,Array.set!_eq_setIfInBounds,show y+n ≠ y+k by omega,inside k (by omega)]
    · intro pos clear
      simp [CopyBytes.writeBytes,ByteArray.set!,Array.set!_eq_setIfInBounds,show y+n ≠ pos by omega,outside pos (by omega)]

theorem copied (found : readObject (.scalar t) a x = some v) (room : y+width t ≤ b.size) :
    Agree (writeObject (.scalar t) b y v) y a x (width t) ∧ Outside b y (width t) (writeObject (.scalar t) b y v) := by
  rw [read] at found
  rw [write]
  obtain ⟨_,inside,outside⟩ := writes b y _ (lane (raw v)) room
  refine ⟨?_,outside⟩
  intro k hi
  rw [Library.Bytes.data_read,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,inside k hi]
  exact (unpack_lane found hi).trans (gather_lane _ _ _ hi)

theorem law (t : Ty) : Law (.scalar t) := by
  have same {a x b y} (h : Agree a x b y (width t)) : readObject (.scalar t) a x = readObject (.scalar t) b y := by
    rw [read,read,gather_eq h]
  constructor
  · intro a x b y h
    rw [size] at h
    exact same h
  · intro a x b y v h fit
    rw [size] at fit ⊢
    obtain ⟨bits,untouched⟩ := copied h fit
    exact ⟨(same bits).trans h,untouched⟩

end Scalar

end ViveProofs.Objects
