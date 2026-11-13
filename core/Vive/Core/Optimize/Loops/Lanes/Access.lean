-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Domain

namespace Vive.Core.Loops.Lanes

/-- A checked byte access indexed by one advancing cursor and an optional
    invariant frame word. Floor division represents repeated samples. -/
structure Span where
  view : Nat
  cursor : Nat
  offset : Nat := 0
  base : Option Nat := none
  scale : Nat := 1
  divisor : Nat := 1
  layout : ByteLayout := .u8
  deriving BEq, Inhabited, Repr

def Span.project? (view : Nat) (layout : ByteLayout) (index : Affine.Index) : Option Span := do
  let [t] := index.terms | none
  guard (0 < t.scale && t.scale < UInt64.size && 0 < t.divisor && t.divisor < UInt64.size &&
    index.offset + layout.bytes < UInt64.size)
  return ⟨view,t.axis,index.offset,index.base,t.scale,t.divisor,layout⟩

def Span.unitByte (s : Span) : Bool :=
  s.base.isNone && s.scale == 1 && s.divisor == 1 && s.layout == .u8

/-- Each lap starts immediately after the preceding field. -/
def Span.contiguous (s : Span) : Bool :=
  s.divisor == 1 && s.scale == s.layout.bytes

/-- A successive cursor starts at or beyond the end of this element. -/
def Span.independentWrites (s : Span) : Bool :=
  s.divisor == 1 && s.layout.bytes ≤ s.scale

def Span.indexAt (s : Span) (origin cursor : Nat) : Nat :=
  origin + s.offset + s.scale * (cursor / s.divisor)

/-- A fitted contiguous field bounds its cursor plus the invariant origin,
    and the cursor plus every constant through the end of the field. -/
theorem Span.fitted_addends (s : Span) {origin cursor extent : Nat} (consecutive : s.contiguous = true)
    (fit : s.indexAt origin cursor + s.layout.bytes ≤ extent) (word : extent < UInt64.size) :
    origin + cursor < UInt64.size ∧ cursor + (s.offset + s.layout.bytes) < UInt64.size := by
  obtain ⟨divisor,scale⟩ := Bool.and_eq_true_iff.mp consecutive
  have divOne : s.divisor = 1 := by simpa using divisor
  have width : s.scale = s.layout.bytes := by simpa using scale
  have positive : 1 ≤ s.layout.bytes := by cases s.layout <;> decide
  have scaled := Nat.mul_le_mul_right cursor positive
  simp only [indexAt,divOne,Nat.div_one,width] at fit
  simp only [Nat.one_mul] at scaled
  omega

/-- An exact unsigned addition is at least each of its operands. -/
theorem exact_add_order (x y : UInt64) (fit : x.toNat + y.toNat < UInt64.size) :
    x ≤ x + y ∧ y ≤ x + y := by
  simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,Nat.mod_eq_of_lt fit]
  omega

/-- One-axis specialization preserves the original affine byte index. -/
theorem Span.project_index {view layout index s} (hit : project? view layout index = some s)
    (coordinates origins : Nat → Nat) :
    s.indexAt ((s.base.map origins).getD 0) (coordinates s.cursor) = index.eval coordinates origins := by
  cases terms : index.terms with
  | nil => simp [project?,terms] at hit
  | cons t tail =>
    cases tail with
    | cons u us => simp [project?,terms] at hit
    | nil =>
      by_cases usable : (0 < t.scale && t.scale < UInt64.size && 0 < t.divisor &&
          t.divisor < UInt64.size && index.offset + layout.bytes < UInt64.size) = true
      · simp [project?,terms,usable,guard] at hit
        subst s
        simp [indexAt,Affine.Index.eval,terms]
      · simp [project?,terms,usable,guard] at hit
        contradiction

/-- The last lane bounds every earlier lane, including every byte of a
    packed element. A duplicated chroma sample has the same address. -/
theorem Span.monotone (s : Span) (origin : Nat) {i j : Nat} (ordered : i ≤ j) :
    s.indexAt origin i ≤ s.indexAt origin j := by
  have q : i / s.divisor ≤ j / s.divisor := by
    by_cases zero : s.divisor = 0
    · simp [zero]
    · exact (Nat.le_div_iff_mul_le (Nat.zero_lt_of_ne_zero zero)).mpr
        (Nat.le_trans (Nat.div_mul_le_self ..) ordered)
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

/-- The packed output ranges of any two source iterations are disjoint.
    Together with source/destination envelope separation this licenses
    parallel-access metadata for a fitted map. -/
theorem Span.writes_disjoint (s : Span) (origin : Nat) {i j : Nat}
    (independent : s.independentWrites) (ordered : i < j) :
    s.indexAt origin i + s.layout.bytes ≤ s.indexAt origin j := by
  simp [independentWrites] at independent
  obtain ⟨divisor,width⟩ := independent
  have stride := Nat.mul_le_mul_left s.scale (show i + 1 ≤ j from ordered)
  simp [Nat.mul_add] at stride
  simp [indexAt,divisor]
  omega

private def scaled (s : Span) (word : Arg → String) (coordinate : String) : String :=
  let q := if s.divisor == 1 then coordinate else s!"({coordinate} / {word (.lit s.divisor.toUInt64)})"
  if s.scale == 1 then q else s!"({q} * {word (.lit s.scale.toUInt64)})"

/-- A preflighted index in target word arithmetic. -/
def Span.indexExpr (s : Span) (word : Arg → String) (lane : Option String := none) : String :=
  let cursor := word (.reg s.cursor)
  let term := scaled s word (lane.elim cursor fun n => s!"({cursor} + {n})")
  let start := s.base.elim term fun i => s!"({word (.reg i)} + {term})"
  if s.offset == 0 then start else s!"({start} + {word (.lit s.offset.toUInt64)})"

/-- Byte length of the envelope for a nonempty fitted group, from its
    first addressed byte to the byte just beyond its final element. -/
def Span.envelopeExpr (s : Span) (word : Arg → String) (count : String) : String :=
  if s.contiguous then
    if s.scale == 1 then count else s!"({count} * {word (.lit s.scale.toUInt64)})"
  else
    let cursor := word (.reg s.cursor)
    let final := s!"({cursor} + ({count} - 1))"
    s!"({scaled s word final} - {scaled s word cursor} + {word (.lit s.layout.bytes.toUInt64)})"

end Vive.Core.Loops.Lanes
