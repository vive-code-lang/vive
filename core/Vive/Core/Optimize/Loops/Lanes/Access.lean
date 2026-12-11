-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Domain
import Vive.Core.IR.ByteLayout

namespace Vive.Core.Loops.Lanes

open IR (Arg)

abbrev Capture := Affine.Term

/-- The invariant coordinate of a lane stream is evaluated at entry. -/
def Capture.apply (c : Capture) (x : UInt64) := (x / c.divisor.toUInt64) * c.scale.toUInt64

def Capture.read (c : Capture) (f : Nat → UInt64) := c.apply (f c.axis)
def Capture.read? (c : Capture) (f : Nat → Option UInt64) := (f c.axis).map c.apply

/-- The origin of a stream is known at loop entry. Its value can come
    from a scaled frame word or the length of a live view. -/
inductive Origin where
  | word (term : Capture)
  | cell (slot : Nat) (width : UInt64)
  | extent (view : Nat)
  deriving DecidableEq, Hashable, Repr

def Origin.resolve {α} (origin : Origin) (term : Capture → α) (extent : Nat → α)
    (cell : Nat → UInt64 → α := fun slot width => term ⟨slot,width.toNat,1⟩) : α :=
  match origin with
  | .word c => term c
  | .cell i k => cell i k
  | .extent view => extent view

/-- A checked byte access indexed by one advancing cursor and an optional
    invariant origin. Floor division represents repeated samples. -/
structure Span where
  view : Nat
  cursor : Nat
  offset : Nat := 0
  base : Option Origin := none
  scale : Nat := 1
  divisor : Nat := 1
  layout : ByteLayout := .u8
  scaleFits : 0 < scale ∧ scale < UInt64.size
  divisorFits : 0 < divisor ∧ divisor < UInt64.size
  tailFits : offset + layout.bytes < UInt64.size
  deriving DecidableEq, Repr

instance : Inhabited Span := ⟨{view := 0, cursor := 0, scaleFits := by decide,
                                divisorFits := by decide, tailFits := by decide}⟩

private def Span.fromTerm? (view : Nat) (layout : ByteLayout) (offset : Nat)
    (t : Affine.Term) (base : Option Origin) : Option Span :=
  if fit : (0 < t.scale ∧ t.scale < UInt64.size) ∧ (0 < t.divisor ∧ t.divisor < UInt64.size) ∧
      offset + layout.bytes < UInt64.size then
    some ⟨view,t.axis,offset,base,t.scale,t.divisor,layout,fit.1,fit.2.1,fit.2.2⟩
  else none

/-- Project a single advancing term with one optional invariant term. -/
def Span.project? (view : Nat) (layout : ByteLayout) (index : Affine.Index) (cursors : Array Nat) : Option Span :=
  let make := Span.fromTerm? view layout index.offset
  let capture := fun (t : Affine.Term) (b : Capture) =>
    if cursors.contains t.axis && !cursors.contains b.axis && b.scale < UInt64.size &&
        0 < b.divisor && b.divisor < UInt64.size then make t (some (.word b)) else none
  match index.base,index.terms with
  | base,[t] => if cursors.contains t.axis then make t (base.map Origin.extent) else none
  | none,[x,y] => if cursors.contains x.axis then capture x y else capture y x
  | _,_ => none

def Span.unitByte (s : Span) : Bool :=
  s.base.isNone && s.scale == 1 && s.divisor == 1 && s.layout == .u8

/-- Each lap starts immediately after the preceding field. -/
def Span.contiguous (s : Span) : Bool :=
  s.divisor == 1 && s.scale == s.layout.bytes

/-- A wrapping stride of minus one cell walks the stream backwards. -/
def Span.descending (s : Span) : Bool :=
  s.divisor == 1 && s.scale + s.layout.bytes == UInt64.size

def Span.indexAt (s : Span) (origin cursor : Nat) : Nat :=
  origin + s.offset + s.scale * (cursor / s.divisor)

def Span.sameStride (s t : Span) : Bool :=
  s.contiguous && t.contiguous && s.scale == t.scale

/-- Matching contiguous streams can share an origin at runtime. -/
def Span.sameStep (s t : Span) : Bool :=
  s.view == t.view && s.sameStride t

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

/-- Projection evaluates the same affine terms with the invariant one first. -/
theorem Span.project_index {view layout index cursors s} (hit : project? view layout index cursors = some s)
    (coord extent : Nat → Nat) :
    s.indexAt ((s.base.map (fun o => o.resolve (fun b => b.scale * (coord b.axis / b.divisor)) extent)).getD 0)
      (coord s.cursor) = index.eval coord extent := by
  unfold project? at hit
  dsimp only at hit
  split at hit <;> try contradiction
  all_goals
    unfold fromTerm? at hit
    repeat' first | split at hit | contradiction
  all_goals
    cases Option.some.inj hit
    simp_all [indexAt,Affine.Index.eval,Origin.resolve,Function.comp_def] <;> omega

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

abbrev Span.Stream := Nat × Nat × Option Origin × Nat × Nat

def Span.stream (s : Span) : Span.Stream := (s.view, s.cursor, s.base, s.scale, s.divisor)

/-- Fields of a dense record advance together. Each keeps its own byte order. -/
structure RecordStream where
  source : Span.Stream
  start : Nat
  bytes : Nat
  fields : Nat
  deriving BEq, Hashable

def Span.field? (s : Span) : Option (RecordStream × Nat) :=
  let bytes := s.layout.bytes
  let cols := s.scale / bytes
  if s.divisor == 1 && s.scale == cols * bytes && [2,4,8].contains cols then
    let col := s.offset / bytes % cols
    some (⟨s.stream,s.offset - col*bytes,bytes,cols⟩,col)
  else none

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


/-- Columns with a common element width and affine origin differ only
    by a constant displacement, even if they occupy separate planes. -/
def Span.contiguousPlanes (s t : Span) : Bool :=
  s.stream == t.stream && s.contiguous && t.contiguous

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

/-- The farthest contiguous field bounds the other accesses sharing its
    view, cursor, invariant base and stride. Keep independent cursors. -/
def Span.endpoints (spans : List Span) : List Span := Id.run do
  unless spans.any (fun s => s.offset > 0 && s.contiguous) do return spans
  let mut last : Std.HashMap Stream Nat := {}
  for s in spans do
    if s.contiguous && s.offset > last.getD s.stream 0 then
      last := last.insert s.stream s.offset
  return spans.filter fun s => !s.contiguous || s.offset == last.getD s.stream 0

def Span.endOffset (s : Span) := s.offset + s.layout.bytes

/-- The leftmost and furthest-ending fields of one affine record. The last
field determines the fitted prefix. Both endpoints bound alias queries. -/
structure RecordWindow where
  first : Span
  last : Span
  same : first.stream = last.stream
  deriving Repr

def RecordWindow.width (w : RecordWindow) := w.last.endOffset - w.first.offset

def RecordWindow.independentWrites (w : RecordWindow) : Bool :=
  w.first.divisor == 1 && w.width ≤ w.first.scale

def RecordWindow.contains (w : RecordWindow) (s : Span) : Prop :=
  w.first.stream = s.stream ∧ w.first.offset ≤ s.offset ∧ s.endOffset ≤ w.last.endOffset

def RecordWindow.extend (w : RecordWindow) (s : Span) (same : w.first.stream = s.stream) : RecordWindow where
  first := if w.first.offset ≤ s.offset then w.first else s
  last := if s.endOffset ≤ w.last.endOffset then w.last else s
  same := by have := w.same; split <;> split <;> simp_all

/-- An in-place read can overlap stores of its own lap if the enlarged
    footprint remains disjoint from every other lap. -/
def RecordWindow.containsInStride (w : RecordWindow) (src : Span) : Bool :=
  if same : w.first.stream = src.stream then (w.extend src same).independentWrites else false

theorem RecordWindow.extend_contains (w : RecordWindow) (s : Span) (same : w.first.stream = s.stream)
    (field : w.contains t ∨ t = s) : (w.extend s same).contains t := by
  unfold contains at *
  rcases field with prev | rfl <;> simp only [extend] <;> split <;> split <;> simp_all <;> omega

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

private def scaledTerm (scale divisor : Nat) (word : Arg → String) (coordinate : String) : String :=
  let q := if divisor == 1 then coordinate else s!"({coordinate} / {word (.lit divisor.toUInt64)})"
  if scale == 1 then q else s!"({q} * {word (.lit scale.toUInt64)})"

private def scaled (s : Span) := scaledTerm s.scale s.divisor

def Origin.expr (origin : Origin) (arg : Arg → String) (fitted := false) :=
  match origin with
  | .word c => scaledTerm c.scale c.divisor arg (arg (.reg c.axis))
  | .cell i k =>
    let x := arg (.reg i)
    let n := arg (.lit k)
    if fitted then s!"({x} * {n})" else s!"({x} > UINT64_MAX / {n} ? UINT64_MAX : {x} * {n})"
  | .extent view => s!"({arg (.reg view)}).len"

/-- A preflighted index in target word arithmetic. -/
def Span.indexExpr (s : Span) (word : Arg → String) (lane : Option String := none) : String :=
  let cursor := word (.reg s.cursor)
  let term := scaled s word (lane.elim cursor fun n => s!"({cursor} + {n})")
  let start := s.base.elim term fun t => s!"({t.expr word true} + {term})"
  if s.offset == 0 then start else s!"({start} + {word (.lit s.offset.toUInt64)})"

/-- Byte length of the envelope for a nonempty fitted group, from its
    first addressed byte to the byte just beyond its final element. -/
private def envelope (s : Span) (bytes : Nat) (word : Arg → String) (count : String) : String :=
  if s.divisor == 1 && s.scale == bytes then
    if s.scale == 1 then count else s!"({count} * {word (.lit s.scale.toUInt64)})"
  else
    let cursor := word (.reg s.cursor)
    let final := s!"({cursor} + ({count} - 1))"
    s!"({scaled s word final} - {scaled s word cursor} + {word (.lit bytes.toUInt64)})"

def Span.envelopeExpr (s : Span) := envelope s s.layout.bytes

def RecordWindow.envelopeExpr (w : RecordWindow) := envelope w.first w.width

end Vive.Core.Loops.Lanes
