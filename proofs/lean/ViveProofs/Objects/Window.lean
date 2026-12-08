-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Objects
import ViveProofs.Objects.Aggregate

namespace ViveProofs.Objects


open Vive.Core Reference

open Interleaving

structure Window where
  shape : ObjectShape
  view : ByteView

namespace Window

abbrev n (w : Window) := w.view.length
abbrev width (w : Window) := w.shape.layout.size
abbrev offset (w : Window) (i : Nat) := w.view.start + i*w.width
abbrev bytes (w : Window) := Interleaving.Objects.scale w.view w.width
abbrev storage (w : Window) (m : Memory) := m.regions[w.view.region]!
abbrev backed (w : Window) (m : Memory) := valid m w.bytes
abbrev storable (w : Window) (m : Memory) := w.backed m ∧ w.view.external
abbrev confined (w : Window) := Confined (covers w.bytes)

def get (w : Window) (m : Memory) (i : Nat) := readObject w.shape (w.storage m) (w.offset i)

def set (w : Window) (m : Memory) (i : Nat) (v : Value) :=
  {m with regions := w.view.region.set m.regions (writeObject w.shape (w.storage m) (w.offset i) v)}

def Loaded (sh : ObjectShape) (v : Value) := ∃ data x, readObject sh data x = some v

variable (w : Window)

theorem loaded (h : w.get m i = some v) : Loaded w.shape v := ⟨_,_,h⟩

theorem room (valid_ : w.backed m) (inside : i < w.n) : w.offset i + w.width ≤ (w.storage m).size := by
  have dest : w.offset w.n ≤ (w.storage m).size := valid_.2.1
  have enough := Nat.mul_le_mul_right w.width inside
  simp only [Nat.succ_mul] at enough
  unfold offset at *
  omega

theorem apart (diff : i ≠ j) : Apart (w.offset i) w.width (w.offset j) w.width := by
  have before (x y : Nat) (lt : x < y) : w.offset x + w.width ≤ w.offset y := by
    have h := Nat.mul_le_mul_right w.width lt
    simp only [Nat.succ_mul] at h
    unfold offset
    omega
  rcases Nat.lt_or_gt_of_ne diff with h | h
  · exact .inl (before _ _ h)
  · exact .inr (before _ _ h)

theorem stored (layout : Law w.shape) (valid_ : w.storable m) (inside : i < w.n) (value : Loaded w.shape v) :
    let after := w.set m i v
    w.confined m after ∧ ∀ j, w.get after j = if j = i then some v else w.get m j := by
  obtain ⟨a,x,found⟩ := value
  obtain ⟨read,outside⟩ := layout.copy found (w.room valid_.1 inside)
  have placed : w.storage (w.set m i v) = writeObject w.shape (w.storage m) (w.offset i) v :=
    ByteRegion.set_self valid_.1.1 valid_.2 _
  constructor
  · apply replaceRegion w.bytes (Backing.object_extent _ _ _ _)
    intro pos other
    change ¬(_ = _ ∧ w.view.start ≤ pos ∧ pos < w.offset w.n) at other
    simp only [eq_self,true_and] at other
    apply outside
    have enough := Nat.mul_le_mul_right w.width inside
    simp only [Nat.succ_mul] at enough
    change pos < w.offset i ∨ w.offset i + w.width ≤ pos
    unfold offset at *
    omega
  · intro j
    rw [get,placed]
    by_cases same : j = i
    · subst j; simpa using read
    · rw [if_neg same]
      exact layout.localRead (outside.window (w.apart (Ne.symm same)))

/-- Both reads precede the writes. An exchange preserves whole
    values and all other outcomes, including invalid encodings. -/
theorem exchanged (layout : Law w.shape) (valid_ : w.storable m) (left : i < w.n) (right : j < w.n)
    (x : w.get m i = some a) (y : w.get m j = some b) :
    let after := w.set (w.set m i b) j a
    w.confined m after ∧ ∀ k, w.get after k = w.get m (if k = i then j else if k = j then i else k) := by
  obtain ⟨left_,hi⟩ := w.stored layout valid_ left (w.loaded y)
  obtain ⟨right_,hj⟩ := w.stored layout ⟨left_.valid valid_.1,valid_.2⟩ right (w.loaded x)
  refine ⟨left_.trans right_,?_⟩
  intro k
  rw [hj,hi]
  by_cases ki : k = i <;> by_cases kj : k = j <;> simp_all

end Window

end ViveProofs.Objects
