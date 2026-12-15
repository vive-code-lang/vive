-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Scan

/-! Streaming the physical rows of a source file. Crossing a line
    boundary advances by one byte past the end of its content. A
    reader of a multi-line declaration can consume additional rows. -/
namespace Vive.Source

def lineEnd (s : String) (i : Nat) : Nat :=
  let pos := fun i (_ : Unit) => i
  Text.walkBytes s s.utf8ByteSize (Nat.le_refl _) (fun _ _ b => b == '\n'.toNat.toUInt8)
    (fun _ _ => ()) pos pos i ()

namespace Rows

theorem lineEnd_ge (source : String) (pos : Nat) : pos ≤ lineEnd source pos := by
  rw [lineEnd,Text.walkBytes]
  split
  · dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (lineEnd_ge source (pos+1))
  · exact Nat.le_refl _
termination_by source.utf8ByteSize - pos

/-- Number of completed rows and position of the next row. -/
structure Cursor where
  byte : Nat := 0
  number : Nat := 0
  deriving Inhabited, DecidableEq

structure Row where
  number : Nat
  slice : Substring
  deriving Inhabited

/-- Indexed headers keep their physical source interval even when
    a catalog supplies its first row of fields on the header. -/
structure HeaderRow extends Row where
  within : slice.startPos.byteIdx ≤ slice.str.utf8ByteSize
  ends : slice.stopPos.byteIdx = lineEnd slice.str slice.startPos.byteIdx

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

/-- Process a row and resume after its claimed extent. Carry the
    cursor coordinates separately through the loop. -/
@[specialize] def visit [Monad m] (source : String) (step : HeaderRow → α → m (α × Extent))
    (pos number : Nat) (s : α) : m α := do
  if live : pos < source.utf8ByteSize then
    let row : HeaderRow := ⟨(Cursor.mk pos number).row source,Nat.le_of_lt live,rfl⟩
    let (a,skip) ← step row s
    let next := row.toRow.after.advance skip
    visit source step next.byte next.number a
  else return s
termination_by source.utf8ByteSize - pos
decreasing_by exact (Cursor.mk pos number).progress live _

/-- A match ends the traversal by withholding the next state. -/
@[inline] def any (source : String) (pred : Substring → Bool) :=
  (visit (m := Option) source (fun r _ => if pred r.slice then none else some ((),{})) 0 0 ()).isNone

@[inline] def foldM (source : String) (step : Row → α → Except String (α × Extent)) (c : Cursor) :=
  visit source (fun r => step r.toRow) c.byte c.number

/-- Fold physical rows in source order without retaining the row array. -/
@[inline] def foldl (source : String) (step : α → Row → α) (c : Cursor) (acc : α) : α :=
  visit (m := Id) source (fun r a => (step a r.toRow,{})) c.byte c.number acc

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
