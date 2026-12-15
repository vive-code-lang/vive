-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RowHead
import Vive.Surface.Lexer

/-! Identify declaration families and fragment calls before the
    compiler selects a module reader. A keyword followed by a name
    has intervening whitespace or a block comment. The binder of a
    static selection can begin immediately after 'for'. -/
namespace Vive.Surface.Frame.FamilyDirective
open Source.RowHead (bare)

def gap (tail : Substring) :=
  (!tail.isEmpty && tail.front.isWhitespace) || (tail.dropPrefix? "/*".toSubstring).isSome

@[inline] def after (row : Substring) (name : String) := (Source.RowHead.dropPrefix? row name).filter gap

@[inline] def starts (row : Substring) (name : String) := (after row name).isSome

/-- Visible token at a given index in the physical row, using the
    scanner's maximal token and trivia spans. -/
def nextWord (source : String) (stop pos : Nat) (skip := 0) : Except String (Option String) :=
  if h : pos < source.utf8ByteSize ∧ pos < stop then
    Lexer.scanStep source "" pos 1 1 h.1 fun i _ _ text =>
      if i.val > stop then .ok none
      else if text.isSome && skip == 0 then .ok text
      else nextWord source stop i.val (if text.isSome then skip-1 else skip)
  else .ok none
termination_by stop-pos
decreasing_by have := i.property; omega

def keyword? (row : Substring) : Option String := do
  let tail ← after row "static"
  (nextWord tail.str tail.stopPos.byteIdx tail.startPos.byteIdx).toOption.join

def selection (row : Substring) := keyword? row == some "for"

def staged (key : Option String) := key.any (["let", "if", "else"].contains ·)

/-- A braced binder may still span three tokens before interpolation. -/
def markerIndex (key : String) := if key == "{" then 4 else 2

/-- Before selection, a computed keyword can look like a tuple destination. -/
@[inline] def binderHead (ts : Array Token) (i : Nat) :=
  let t := ts[i+1]!
  if t.isDelimiter && t.text == "," then i+1 else i

def isBinding (ts : Array Token) (i : Nat) : Bool :=
  let first := binderHead ts i
  let pos := first + markerIndex ts[first+1]!.text
  ts[pos]?.any (fun t => t.text == ":=" && t.line == ts[i]!.line)

def operation (ts : Array Token) (i : Nat) :=
  if isBinding ts i then "let" else ts[i+1]!.text

/-- Stop at the assignment marker. A comment in the value can close
    on a later row, after we have selected the source reader. -/
def control? (row : Substring) : Option String := do
  let key ← keyword? row
  if key == "for" || staged (some key) then return key
  let op := nextWord row.str row.stopPos.byteIdx row.startPos.byteIdx (markerIndex key)
  if op.toOption.join == some ":=" then some "let" else none

def control (row : Substring) := (control? row).isSome

@[inline] def pair (row : Substring) (first second : String) :=
  (after row first).any fun tail =>
    (nextWord tail.str tail.stopPos.byteIdx tail.startPos.byteIdx).toOption.join == some second

def applies (row : Substring) := starts row "instantiate"

private def fragment (row : Substring) := starts row "fragment" || pair row "asm" "fragment"

def assembly (row : Substring) := pair (bare row) "asm" "fragment"
def statement (row : Substring) := fragment (bare row)
def defines (row : Substring) :=
  let row := bare row
  starts row "family" || fragment row

def invokes (row : Substring) := row.front.isWhitespace && starts row.trimLeft "expand"

def any (row : Substring) :=
  selection row || defines row || applies row || invokes row

end Vive.Surface.Frame.FamilyDirective
