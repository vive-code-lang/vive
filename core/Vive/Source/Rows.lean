-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! Streaming the physical rows of a source file. Crossing a line
    boundary advances by one byte past the end of its content. A
    reader of a multi-line declaration can consume additional rows. -/
namespace Vive.Source

def lineEnd (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    if s.getUtf8Byte i h == '\n'.toNat.toUInt8 then i else lineEnd s (i+1)
  else i
termination_by s.utf8ByteSize - i

private theorem nextByte {i stop : UInt32} (live : i < stop) : (i+1).toNat = i.toNat+1 := by
  rw [UInt32.toNat_add]
  change (i.toNat + 1) % UInt32.size = i.toNat + 1
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (UInt32.lt_iff_toNat_lt.mp live) stop.toNat_lt_size)

/-- Use an unboxed index while proving equality to the natural-number scan. -/
private def byteEnd (s : String) (stop : UInt32) (extent : stop.toNat = s.utf8ByteSize) (i : UInt32) :
    {j : Nat // j = lineEnd s i.toNat} :=
  if h : i < stop then
    have pos : i.toNat < s.utf8ByteSize := extent ▸ UInt32.lt_iff_toNat_lt.mp h
    if end_ : s.getUtf8Byte i.toNat pos == '\n'.toNat.toUInt8 then
      ⟨i.toNat, by rw [lineEnd,dif_pos pos,if_pos end_]⟩
    else
      let next := byteEnd s stop extent (i+1)
      ⟨next.val, next.property.trans (by rw [nextByte h, lineEnd.eq_1 s i.toNat,dif_pos pos,if_neg end_])⟩
  else ⟨i.toNat, by rw [lineEnd,dif_neg (by simpa [UInt32.lt_iff_toNat_lt,extent] using h)]⟩
termination_by stop.toNat - i.toNat
decreasing_by rw [nextByte h]; have := UInt32.lt_iff_toNat_lt.mp h; omega

/-- Use the narrow index only when the conversion preserves both offsets. -/
private def lineScan (s : String) (i : Nat) :=
  let stop := UInt32.ofNat s.utf8ByteSize
  let pos := UInt32.ofNat i
  if fits : stop.toNat = s.utf8ByteSize ∧ pos.toNat = i then (byteEnd s stop fits.1 pos).val
  else lineEnd s i

@[csimp] private theorem lineEnd_eq : lineEnd = lineScan := by
  funext s i
  unfold lineScan
  dsimp only
  split
  · rename_i fits
    rw [(byteEnd ..).property, fits.2]
  · rfl

namespace Rows

theorem lineEnd_ge (source : String) (pos : Nat) : pos ≤ lineEnd source pos := by
  rw [lineEnd]
  split
  · split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (lineEnd_ge source (pos+1))
  · exact Nat.le_refl _
termination_by source.utf8ByteSize - pos

/-- Number of completed rows and position of the next row. -/
structure Cursor where
  byte : Nat := 0
  number : Nat := 0
  deriving Inhabited

structure Row where
  number : Nat
  slice : Substring
  deriving Inhabited

@[inline] def Cursor.row (cursor : Cursor) (source : String) : Row :=
  ⟨cursor.number + 1,source,⟨cursor.byte⟩,⟨lineEnd source cursor.byte⟩⟩

@[inline] def Row.after (row : Row) : Cursor := ⟨row.slice.stopPos.byteIdx + 1,row.number⟩

/-- Additional input consumed after a declaration header. -/
structure Extent where
  bytes : Nat := 0
  lines : Nat := 0
  deriving Inhabited

def Cursor.extent (start stop : Cursor) : Extent := ⟨stop.byte - start.byte,stop.number - start.number⟩
@[inline] def Cursor.advance (start : Cursor) (skip : Extent) : Cursor :=
  ⟨start.byte + skip.bytes,start.number + skip.lines⟩

/-- Reading a row advances the cursor even when the content is empty.
    A declaration can consume more bytes after the row. -/
theorem Cursor.progress (c : Cursor) {source : String} (inside : c.byte < source.utf8ByteSize)
    (extra : Nat := 0) :
    source.utf8ByteSize - ((c.row source).after.byte + extra) < source.utf8ByteSize - c.byte :=
  have next : c.byte < (c.row source).after.byte := Nat.lt_succ_of_le (lineEnd_ge source c.byte)
  Nat.sub_lt_sub_left inside (Nat.lt_of_lt_of_le next (Nat.le_add_right ..))

/-- Continue with the state returned for each row. The first row with
    no successor state terminates the search. -/
@[specialize] def seekBy (source : String) (step : Row → α → Option α) (cursor : Cursor)
    (state : α) : Cursor × Option Row :=
  if _h : cursor.byte < source.utf8ByteSize then
    let row := cursor.row source
    match step row state with
    | none => (cursor,some row)
    | some next => seekBy source step row.after next
  else (cursor,none)
termination_by source.utf8ByteSize - cursor.byte
decreasing_by exact cursor.progress _h

/-- Return the cursor at the first row satisfying the predicate, or
    the final cursor at EOF. The caller may consume the matched row. -/
@[inline] def seek (source : String) (pred : Substring → Bool) (cursor : Cursor) :=
  seekBy source (fun r _ => if pred r.slice then none else some ()) cursor ()

def any (source : String) (pred : Substring → Bool) := (seek source pred {}).2.isSome

/-- Process one header or body row, then resume after any extra rows
    that the declaration reader has already consumed. -/
@[specialize] def foldM (source : String) (step : Row → α → Except String (α × Extent))
    (cursor : Cursor) (acc : α) : Except String α := do
  if _h : cursor.byte < source.utf8ByteSize then
    let row := cursor.row source
    let (a,skip) ← step row acc
    foldM source step (row.after.advance skip) a
  else return acc
termination_by source.utf8ByteSize - cursor.byte
decreasing_by exact cursor.progress _h _

/-- Fold physical rows in source order without retaining the row array. -/
@[specialize] def foldl (source : String) (step : α → Row → α) (c : Cursor) (acc : α) : α :=
  if _h : c.byte < source.utf8ByteSize then
    let row := c.row source
    foldl source step row.after (step acc row)
  else acc
termination_by source.utf8ByteSize - c.byte
decreasing_by exact c.progress _h

/-- Collect selected rows from the original stream in order. -/
@[inline] def collectWith (source : String) (pick : Row → Option α) (c : Cursor) (out : Array α) : Array α :=
  foldl source (fun a row => match pick row with | some x => a.push x | none => a) c out

@[inline] def collect (source : String) (c : Cursor) (out : Array Row) := collectWith source some c out

/-- Physical rows in file order, each referencing its original substring. -/
def all (source : String) := collect source {} #[]

/-- Materialize physical fields, including the empty field after a final LF. -/
def fields (source : String) : Array String :=
  let step := fun (s : Nat × Array String) (r : Row) => (r.after.byte,s.2.push r.slice.toString)
  let (stop,rows) := foldl source step {} (0,#[])
  if stop == source.utf8ByteSize then rows.push "" else rows

end Rows
end Vive.Source
