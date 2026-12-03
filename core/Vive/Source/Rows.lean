-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax
import Vive.Surface.Lexer.Lines

/-! Streaming the physical rows of a source file. Crossing a line
    boundary advances by one byte past the end of its content. A
    reader of a multi-line declaration can consume additional rows. -/
namespace Vive.Source.Rows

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
decreasing_by
  have := lineEnd_ge source cursor.byte
  simp only [row,Cursor.row,Row.after]
  omega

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
decreasing_by
  have := lineEnd_ge source cursor.byte
  simp only [row,Cursor.row,Row.after,Cursor.advance]
  omega

/-- Collect selected rows from the original stream in order. -/
@[specialize] def collectWith (source : String) (pick : Row → Option α) (c : Cursor) (out : Array α) : Array α :=
  if _h : c.byte < source.utf8ByteSize then
    let row := c.row source
    let next := match pick row with | some x => out.push x | none => out
    collectWith source pick row.after next
  else out
termination_by source.utf8ByteSize - c.byte
decreasing_by
  have := lineEnd_ge source c.byte
  simp only [row,Cursor.row,Row.after]
  omega

@[inline] def collect (source : String) (c : Cursor) (out : Array Row) := collectWith source some c out

/-- Physical rows in file order, each referencing its original substring. -/
def all (source : String) := collect source {} #[]

def topLevel (row : Substring) :=
  !row.trim.isEmpty && !row.front.isWhitespace && row.front != '#' &&
    (row.dropPrefix? "/*".toSubstring).isNone && (row.dropPrefix? "//".toSubstring).isNone

def indentStep (row : Row) (pending : Nat) : Option Nat :=
  if pending > 0 then some (pending-1)
  else if topLevel row.slice then none
  else some (Surface.Lexer.continued row.slice)

def endIndented (source : String) (start : Cursor) := (seekBy source indentStep start 0).1

/-- The exact source after an indented declaration's header and before
    the next top-level row or EOF. A separating LF belongs to the body. -/
def indented (header : Row) : String × Cursor :=
  let source := header.slice.str
  let start := header.after
  let stop := endIndented source start
  (source.extract ⟨start.byte⟩ ⟨stop.byte⟩,stop)

end Vive.Source.Rows
