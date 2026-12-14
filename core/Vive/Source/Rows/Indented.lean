-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.RowHead
import Vive.Surface.Frame.Logical.Rows

namespace Vive.Source.Rows

@[inline] def topLevel (row : Substring) :=
  !row.isEmpty && !row.front.isWhitespace && row.front != '#' &&
    (RowHead.dropPrefix? row "/*").isNone && (RowHead.dropPrefix? row "//").isNone

@[inline] def blank (row : Substring) :=
  let head := row.trimLeft
  head.isEmpty || head.front == '#'

/-- The last physical row of a header, including parenthesized continuations. -/
def Row.through (row : Row) : Nat → Row
  | 0 => row
  | n+1 =>
    let source := row.slice.str
    if row.after.byte < source.utf8ByteSize then (row.after.row source).through n else row

def Row.headerSkip (r : Row) : Nat → Extent
  | 0 => {}
  | n+1 => r.after.extent (r.through (n+1)).after

/-- Declarations are read from the lexical view of the file. -/
def endIndented (source : String) (start : Cursor) := (seek source topLevel start).1

open Surface.Lexer (ascii)

def plainDepth.scan (s : String) (i stop depth : Nat) (bound : stop ≤ s.utf8ByteSize) : Option Nat :=
  Text.walkBytes s stop bound
    (fun _ _ b => b >= 128 || b == ascii '"' || b == ascii '`' || b == ascii '#' || b == ascii '/')
    (fun d b => if b == ascii '(' then d+1 else if b == ascii ')' then d-1 else d)
    (fun _ _ => none) (fun _ d => some d) i depth

/-- Count directly on ASCII rows without a string, quoted name or
    possible comment opener. Other rows keep their lexical spans. -/
@[inline] def plainDepth (row : Substring) (depth : Nat) :=
  plainDepth.scan row.str row.startPos.byteIdx (min row.stopPos.byteIdx row.str.utf8ByteSize) depth (Nat.min_le_right ..)

@[inline] def nesting (row : Substring) (depth : Nat) : Nat :=
  match plainDepth row depth with
  | some n => n
  | none =>
    if depth == 0 && !row.contains '(' then 0 else
    match Surface.lex "" row.toString 1 with
    | .ok ts => ts.foldl (fun n (t : Surface.Token) => Surface.Frame.Logical.Rows.depthAfter t.text n) depth
    | .error _ => depth

@[inline] def bodyStep (r : Row) (depth : Nat) : Option Nat :=
  if depth == 0 && topLevel r.slice then none
  else some (nesting r.slice depth)

def bodyEnd (source : String) (start : Cursor) (depth := 0) :=
  (seekBy source bodyStep start depth).1

/-- Header discovery and lowering traverse the same declaration. Keep
    the end of its indented body with the source and starting cursor. -/
structure BodyRange where
  source : String
  start : Cursor
  stop : Cursor := bodyEnd source start
  exact_ : stop = bodyEnd source start := by rfl

def BodyRange.capture (r : Row) : BodyRange :=
  {source := r.slice.str,start := r.after}

def BodyRange.read (source : String) (start : Cursor) (_cached : Option BodyRange) :=
  bodyEnd source start

/-- Replacement trials can change the source or the starting row. -/
private def reuse (source : String) (start : Cursor) (cached : Option BodyRange) :=
  match cached with
  | some b => if b.start = start ∧ b.source = source then b.stop else bodyEnd source start
  | none => bodyEnd source start

@[csimp] theorem BodyRange.read_eq : BodyRange.read = reuse := by
  funext source start cached
  cases cached with
  | none => rfl
  | some b =>
    simp only [BodyRange.read,reuse]
    split
    · rename_i same
      rw [b.exact_,same.1,same.2]
    · rfl

def Row.declarationSkip (r : Row) (trailing : Nat) (instructions : Bool) (cached : Option BodyRange := none) :=
  if instructions then r.headerSkip trailing
  else r.after.extent (BodyRange.read r.slice.str (r.through trailing).after cached)

/-- The exact source after an indented declaration's header and before
    the next top-level row or EOF. A separating LF belongs to the body. -/
def indented (header : Row) (cached : Option BodyRange := none) : String × Cursor :=
  let source := header.slice.str
  let start := header.after
  let stop := BodyRange.read source start cached
  (source.extract ⟨start.byte⟩ ⟨stop.byte⟩,stop)

end Vive.Source.Rows
