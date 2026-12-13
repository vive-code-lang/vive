-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows
import Vive.Source.RowHead
import Vive.Surface.Frame.Logical.Rows

namespace Vive.Source.Rows

def topLevel (row : Substring) :=
  !row.isEmpty && !row.front.isWhitespace && row.front != '#' &&
    (RowHead.dropPrefix? row "/*").isNone && (RowHead.dropPrefix? row "//").isNone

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
  if h : i < stop then
    let b := s.getUtf8Byte i (by omega)
    if b >= 128 || b == ascii '"' || b == ascii '`' || b == ascii '#' || b == ascii '/' then none
    else
      let next := if b == ascii '(' then depth+1 else if b == ascii ')' then depth-1 else depth
      plainDepth.scan s (i+1) stop next bound
  else some depth
termination_by stop-i

@[inline] private def parens (s : String) (last : Nat) (bound : last ≤ s.utf8ByteSize)
    (i : Nat) (h : i < last) (depth : Nat) :
    Text.ByteStep (fun n d => plainDepth.scan s n last d bound) i depth := by
  have eq := plainDepth.scan.eq_1 s i last depth bound
  rw [dif_pos h] at eq
  dsimp only at eq
  split at eq
  · exact .stop none eq.symm
  · exact .next _ eq.symm

private def depthScan (s : String) (i last depth : Nat) (bound : last ≤ s.utf8ByteSize) :=
  (Text.byteScan last _ (parens s last bound) (fun j h d =>
    ⟨some d,by rw [plainDepth.scan,dif_neg h]⟩) i depth).val

@[csimp] private theorem depth_eq : plainDepth.scan = depthScan := by
  funext s i last depth bound
  symm; exact (Text.byteScan ..).property

/-- Count directly on ASCII rows without a string, quoted name or
    possible comment opener. Other rows keep their lexical spans. -/
def plainDepth (row : Substring) (depth : Nat) :=
  plainDepth.scan row.str row.startPos.byteIdx (min row.stopPos.byteIdx row.str.utf8ByteSize) depth (Nat.min_le_right ..)

def nesting (row : Substring) (depth : Nat) : Nat :=
  match plainDepth row depth with
  | some n => n
  | none =>
    if depth == 0 && !row.contains '(' then 0 else
    match Surface.lex "" row.toString 1 with
    | .ok ts => ts.foldl (fun n (t : Surface.Token) => Surface.Frame.Logical.Rows.depthAfter t.text n) depth
    | .error _ => depth

def bodyStep (r : Row) (depth : Nat) : Option Nat :=
  if depth == 0 && topLevel r.slice then none
  else some (nesting r.slice depth)

def bodyEnd (source : String) (start : Cursor) (depth := 0) :=
  (seekBy source bodyStep start depth).1

def Row.declarationSkip (r : Row) (trailing : Nat) (instructions : Bool) :=
  if instructions then r.headerSkip trailing
  else r.after.extent (bodyEnd r.slice.str (r.through trailing).after)

/-- The exact source after an indented declaration's header and before
    the next top-level row or EOF. A separating LF belongs to the body. -/
def indented (header : Row) : String × Cursor :=
  let source := header.slice.str
  let start := header.after
  let stop := bodyEnd source start
  (source.extract ⟨start.byte⟩ ⟨stop.byte⟩,stop)

end Vive.Source.Rows
