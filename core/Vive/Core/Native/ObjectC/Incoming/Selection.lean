-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Incoming.Storage
import Vive.Core.Native.ObjectC.Arrays.Region

namespace Vive.Core.Native.ObjectC.Incoming
open Reference Reference.Interleaving
open C.Objects (View)
open C.Objects.Machine (Datum)
variable {d : View} {t : ObjectShape} {xs ys : Subarray Value} {i n : UInt64}

private def narrow (d : View) (i n : UInt64) (width : Nat) : View := ⟨d.region,d.position i width,n⟩

theorem Origin.displacement (o : Origin p base m d t) (fit : i.toNat ≤ d.length.toNat) :
    (d.position i t.layout.size).toNat = d.start.toNat+i.toNat*t.layout.size := by
  apply ObjectC.position
  have room := o.live.resident.bound
  have lim := o.live.resident.extent
  have small := Nat.mul_le_mul_right t.layout.size fit
  omega

theorem Origin.narrowed (o : Origin p base m d t) (fit : i.toNat+n.toNat ≤ d.length.toNat) :
    Origin p base m (narrow d i n t.layout.size) t := by
  let d' := narrow d i n t.layout.size
  have loc : d'.start.toNat = d.start.toNat+i.toNat*t.layout.size := o.displacement (by omega)
  have room := Nat.mul_le_mul_right t.layout.size fit
  rw [Nat.add_mul] at room
  have hi : d'.start.toNat+n.toNat*t.layout.size ≤ d.start.toNat+d.length.toNat*t.layout.size := by omega
  have lo : d.start.toNat ≤ d'.start.toNat := by omega
  have part : ByteOrigin.Within ((logical d).extent t.layout.size) ((logical d').extent t.layout.size) := by
    rw [ByteView.extent_eq,ByteView.extent_eq]
    exact ⟨rfl,lo,hi⟩
  exact ⟨o.aligned,o.live.derived rfl (part.backed o.live.resident.valid),o.protects.inside part⟩

theorem Range.narrowed (rng : Range p base m d t xs) (got : Span.project xs i.toNat n.toNat = some ys) :
    Range p base m (narrow d i n t.layout.size) t ys := by
  have len : d.length.toNat = xs.size := rng.cells.length
  have bound : i.toNat+n.toNat ≤ d.length.toNat := by rw [len]; exact (Arrays.projects got).1
  have off := rng.origin.displacement (i := i) (by omega)
  have selected := Arrays.restrict rng.cells got
  refine ⟨rng.origin.narrowed bound,?_⟩
  simpa [capture,narrow,C.Objects.Arrays.narrow,off] using selected

theorem Range.item (rng : Range p base m d t xs) (ok : i < d.length) :
    ∃ value, xs[i.toNat]? = some value ∧ Item p base m (C.Objects.Incoming.item d i t.layout.size) t value := by
  have lt := UInt64.lt_iff_toNat_lt.mp ok
  have o := rng.origin.narrowed (i := i) (n := 1) (by simpa using lt)
  obtain ⟨val,h,member⟩ := rng.cells.members i.toNat lt
  refine ⟨val,h,o,rfl,?_⟩
  have off := rng.origin.displacement (Nat.le_of_lt lt)
  simpa [C.Objects.Incoming.item,off,capture] using member

private theorem misses (d : View) (i n : UInt64) :
    (i > d.length || n > d.length-i) = decide (d.length.toNat < i.toNat+n.toNat) := by
  by_cases large : d.length < i
  · have lt := UInt64.lt_iff_toNat_lt.mp large
    simp [large]; omega
  rw [show (decide (i>d.length)) = false by simp [large],Bool.false_or]
  have le_ : i.toNat ≤ d.length.toNat := by simpa [UInt64.lt_iff_toNat_lt] using large
  have sub := UInt64.toNat_sub_of_le d.length i (UInt64.le_iff_toNat_le.mpr le_)
  simp [UInt64.lt_iff_toNat_lt,sub]
  omega

theorem window (d : View) (i n : UInt64) (width : Nat) :
    C.Objects.Incoming.window d i n width =
      if d.length.toNat < i.toNat+n.toNat then none
      else some (if n.toNat = 0 then .emptySlice else .descriptor (narrow d i n width)) := by
  simp only [C.Objects.Incoming.window,misses,decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

def Supplies (p : Addresses) (base : C.Objects.Machine.Bases) (m : Memory) (t : ObjectShape)
    (d : View) (xs : Subarray Value) := Range p base m d t xs ∨ d.length = 0 ∧ xs.size = 0

theorem Supplies.length (s : Supplies p base m t d xs) : d.length.toNat = xs.size := by
  rcases s with s | ⟨z,h⟩
  · exact s.cells.length
  · simp [z,h]

theorem Supplies.range (s : Supplies p base m t d xs) (pos : 0 < xs.size) : Range p base m d t xs := by
  rcases s with s | ⟨_,h⟩
  · exact s
  · omega

theorem Supplies.window (s : Supplies p base m t d xs) (got : Span.project xs i.toNat n.toNat = some ys) :
    ∃ value, C.Objects.Incoming.window d i n t.layout.size = some value ∧
      Physical p base m t false (.slice ys.array ys.start ys.stop) value := by
  have ⟨bound,len,_⟩ := Arrays.projects got
  rw [Incoming.window,s.length,if_neg (Nat.not_lt.mpr bound)]
  by_cases z : n.toNat = 0
  · rw [if_pos z]; exact ⟨_,rfl,.empty (len.trans z)⟩
  rw [if_neg z]; exact ⟨_,rfl,.range ((s.range (by omega)).narrowed got)⟩

end Vive.Core.Native.ObjectC.Incoming
