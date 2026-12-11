-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Domain
import Vive.Core.IR.ByteLayout

namespace Vive.Core.Loops.Lanes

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

/-- Columns with a common element width and affine origin differ only
    by a constant displacement, even if they occupy separate planes. -/
def Span.contiguousPlanes (s t : Span) : Bool :=
  s.stream == t.stream && s.contiguous && t.contiguous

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

end Vive.Core.Loops.Lanes
