-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Access

namespace Vive.Core.Loops.Lanes

/-- The strict distance guard is sufficient for all three supported source
tests, including an equality-terminated or inclusive loop. -/
theorem group_progress {start stop width lane : Nat}
    (fits : width ≤ stop - start) (active : lane < width) :
    start + lane < stop ∧ start + width ≤ stop := by omega

/-- If the first addresses coincide, every lap visits the same byte interval
    in both streams and ends before any later lap. -/
theorem Span.sameStride_pointwise (s t : Span) (h : s.sameStride t)
    (start : s.indexAt a i = t.indexAt b j) (later : k < l) :
    s.indexAt a (i + k) = t.indexAt b (j + k) ∧ s.layout.bytes = t.layout.bytes ∧
    s.indexAt a (i + k) + s.layout.bytes ≤ t.indexAt b (j + l) := by
  simp only [sameStride, contiguous, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨ds, ws⟩, dt, wt⟩, step⟩ := h
  have next := Nat.mul_le_mul_left t.scale (show k + 1 ≤ l by omega)
  simp only [indexAt, ds, dt, Nat.div_one, step, Nat.mul_add, Nat.mul_one] at *
  omega

/-- A fitted contiguous field bounds its cursor plus the invariant origin,
    and the cursor plus every constant through the end of the field. -/
theorem Span.fitted_addends (s : Span) {origin cursor extent : Nat} (consecutive : s.contiguous = true)
    (fit : s.indexAt origin cursor + s.layout.bytes ≤ extent) (word : extent < UInt64.size) :
    origin + cursor < UInt64.size ∧ cursor + (s.offset + s.layout.bytes) < UInt64.size := by
  obtain ⟨divisor,scale⟩ := Bool.and_eq_true_iff.mp consecutive
  have divOne : s.divisor = 1 := by simpa using divisor
  have width : s.scale = s.layout.bytes := by simpa using scale
  have positive : 1 ≤ s.layout.bytes := width ▸ s.scaleFits.1
  have scaled := Nat.mul_le_mul_right cursor positive
  simp only [indexAt,divOne,Nat.div_one,width] at fit
  simp only [Nat.one_mul] at scaled
  omega

/-- An exact unsigned addition is at least each of its operands. -/
theorem exact_add_order (x y : UInt64) (fit : x.toNat + y.toNat < UInt64.size) :
    x ≤ x + y ∧ y ≤ x + y := by
  simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,Nat.mod_eq_of_lt fit]
  omega

/-- The last lane bounds every earlier lane, including every byte of a
    packed element. A duplicated chroma sample has the same address. -/
theorem Span.monotone (s : Span) (origin : Nat) {i j : Nat} (ordered : i ≤ j) :
    s.indexAt origin i ≤ s.indexAt origin j := by
  have q : i / s.divisor ≤ j / s.divisor :=
    (Nat.le_div_iff_mul_le s.divisorFits.1).mpr (Nat.le_trans (Nat.div_mul_le_self ..) ordered)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left s.scale q) _

theorem Span.lane_fits (s : Span) {origin first count lane extent : Nat}
    (last : s.indexAt origin (first + count - 1) + s.layout.bytes ≤ extent)
    (active : lane < count) : s.indexAt origin (first + lane) + s.layout.bytes ≤ extent :=
  Nat.le_trans (Nat.add_le_add_right (s.monotone origin (by omega)) _) last

/-- A physical overlap check covers the entire half-open range, including
    holes between strided elements and repeated reads of a floored sample. -/
theorem Span.envelope_covers (s : Span) {origin first count lane : Nat} (active : lane < count) :
    let start := s.indexAt origin first
    let bytes := s.scale * ((first + count - 1) / s.divisor) -
      s.scale * (first / s.divisor) + s.layout.bytes
    start ≤ s.indexAt origin (first + lane) ∧
      s.indexAt origin (first + lane) + s.layout.bytes ≤ start + bytes := by
  have before := s.monotone origin (show first ≤ first + lane by omega)
  have after := s.monotone origin (show first + lane ≤ first + count - 1 by omega)
  simp only [indexAt] at *
  omega

/-- Element i of one stream has the address of its column in record i. -/
theorem Span.field_address (s : Span) (base i : Nat) (hit : s.field? = some (record,col)) :
    s.indexAt base i = base + record.start + (i * record.fields + col) * record.bytes := by
  let width := s.layout.bytes
  let fields := s.scale / width
  let pos := s.offset / width % fields
  have offset : pos * width ≤ s.offset :=
    Nat.le_trans (Nat.mul_le_mul_right width (Nat.mod_le _ _)) (Nat.div_mul_le_self _ _)
  unfold field? at hit
  dsimp only at hit
  split at hit
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨d,scale⟩,_⟩ := ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
    change indexAt s base i = base + (s.offset - pos*width) + (i*fields + pos)*width
    simp only [indexAt,d,Nat.div_one,Nat.add_mul]
    calc
      base + s.offset + s.scale * i = base + ((s.offset - pos*width) + pos*width) + (fields * width)*i := by
        rw [Nat.sub_add_cancel offset, ← scale]
      _ = _ := by ac_rfl
  · cases hit

/-- A complete element in the later plane covers the earlier endpoint. -/
theorem Span.plane_end_le (s t : Span) (planes : s.contiguousPlanes t)
    (offset : s.offset ≤ t.offset) :
    s.indexAt origin i + s.layout.bytes ≤ t.indexAt origin i + t.layout.bytes := by
  simp only [contiguousPlanes, Bool.and_eq_true, beq_iff_eq, stream, Prod.mk.injEq,
    contiguous] at planes
  obtain ⟨⟨⟨_, _, _, scale, divisor⟩, _, ws⟩, _, wt⟩ := planes
  simp only [indexAt, scale, divisor]
  omega

/-- Within the clipped non-wrapping range, dividing the displacement by
    the element width gives the maximal disjoint prefix. -/
theorem Span.plane_separation (s t : Span) (planes : s.contiguousPlanes t)
    (offset : s.offset ≤ t.offset) :
    n ≤ (t.offset - s.offset) / s.scale ↔ s.indexAt origin i + n * s.scale ≤ t.indexAt origin i := by
  simp only [contiguousPlanes, Bool.and_eq_true, beq_iff_eq, stream, Prod.mk.injEq] at planes
  obtain ⟨⟨⟨_, _, _, scale, divisor⟩, _⟩, _⟩ := planes
  rw [Nat.le_div_iff_mul_le s.scaleFits.1]
  simp only [indexAt, scale, divisor]
  omega

/-- A preflight on the last field covers every accessed byte, even when the
fields appear in a different source order or the record contains padding. -/
theorem RecordWindow.field_bounds (w : RecordWindow) (inside : w.contains s) (origin cursor : Nat) :
    w.first.indexAt origin cursor ≤ s.indexAt origin cursor ∧
    s.indexAt origin cursor + s.layout.bytes ≤ w.last.indexAt origin cursor + w.last.layout.bytes := by
  obtain ⟨a,lo,hi⟩ := inside
  have b := w.same
  simp only [Span.stream, Prod.mk.injEq] at a b
  simp only [Span.indexAt, ← a.2.2.2.1, ← a.2.2.2.2, ← b.2.2.2.1, ← b.2.2.2.2]
  unfold Span.endOffset at hi
  omega

/-- Cross-lap independence licenses parallel access metadata and field-major
commit of staged writes. Stores in the same lap keep source order. -/
theorem RecordWindow.writes_disjoint (w : RecordWindow) (origin : Nat) {i j : Nat}
    (aInside : w.contains a) (bInside : w.contains b)
    (independent : w.independentWrites) (ordered : i < j) :
    a.indexAt origin i + a.layout.bytes ≤ b.indexAt origin j := by
  have left := (w.field_bounds aInside origin i).2
  have right := (w.field_bounds bInside origin j).1
  apply Nat.le_trans left
  apply Nat.le_trans _ right
  simp [independentWrites, width, Span.endOffset] at independent
  have same := w.same
  simp only [Span.stream, Prod.mk.injEq] at same
  have stride := Nat.mul_le_mul_left w.first.scale (show i + 1 ≤ j from ordered)
  simp [Nat.mul_add] at stride
  simp [Span.indexAt, ← same.2.2.2.1, ← same.2.2.2.2, independent.1]
  omega

end Vive.Core.Loops.Lanes
