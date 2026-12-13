-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.RowHead
import Vive.Surface.Lexer

/-! Identify declaration families and fragment calls before the
    compiler selects a module reader. A keyword followed by a name
    has intervening whitespace or a block comment. The binder of a
    static selection can begin immediately after 'for'. -/
namespace Vive.Surface.Frame.FamilyDirective

def gap (tail : Substring) :=
  (!tail.isEmpty && tail.front.isWhitespace) || (tail.dropPrefix? "/*".toSubstring).isSome

@[inline] def after (row : Substring) (name : String) := (Source.RowHead.dropPrefix? row name).filter gap

@[inline] def starts (row : Substring) (name : String) := (after row name).isSome

/-- First visible token within the physical row, using the mixed
    scanner's maximal token and trivia spans. -/
def nextWord (source : String) (stop pos : Nat) : Except String (Option String) :=
  if h : pos < source.utf8ByteSize ∧ pos < stop then
    Lexer.scanStep source "" true pos 1 1 h.1 fun i _ _ text =>
      if i.val > stop then .ok none
      else if text.isSome then .ok text
      else nextWord source stop i.val
  else .ok none
termination_by stop-pos
decreasing_by have := i.property; omega

def keyword? (row : Substring) : Option String := do
  let tail ← after row "static"
  (nextWord tail.str tail.stopPos.byteIdx tail.startPos.byteIdx).toOption.join

def selection (row : Substring) := keyword? row == some "for"

def staged (key : Option String) := key.any (["let", "if", "else"].contains ·)

/-- A braced binder may still span three tokens before interpolation. -/
def shortBinding (ts : Array Token) (i : Nat) : Bool :=
  let pos := if ts[i+1]!.text == "{" then i+4 else i+2
  ts[pos]?.any (fun t => t.text == ":=" && t.line == ts[i]!.line)

/-- Both binding forms use the same static initializer and lexical scope. -/
def operation (ts : Array Token) (i : Nat) :=
  if shortBinding ts i then "let" else ts[i+1]!.text

def bindingHead (ts : Array Token) (i : Nat) : Nat × String :=
  if ts[i+1]!.text == "let" then (i+2,"=") else (i+1,":=")

/-- Name the directive before selecting a declaration or assembly row. -/
def control? (row : Substring) : Option String := do
  let key ← keyword? row
  if key == "for" || staged (some key) then return key
  let ts ← (lexFrame "" row.toString 1).toOption
  guard (shortBinding ts 0)
  return "let"

def control (row : Substring) := (control? row).isSome

@[inline] def pair (row : Substring) (first second : String) :=
  (after row first).any fun tail =>
    (nextWord tail.str tail.stopPos.byteIdx tail.startPos.byteIdx).toOption.join == some second

def applies (row : Substring) := starts row "instantiate" || pair row "defaults" ".."

def head (row : Substring) := (Source.RowHead.after? row "pub").getD row

private def fragment (row : Substring) := starts row "fragment" || pair row "asm" "fragment"

def assembly (row : Substring) := pair (head row) "asm" "fragment"
def statement (row : Substring) := fragment (head row)
def defines (row : Substring) :=
  let row := head row
  starts row "family" || fragment row

def invokes (row : Substring) := row.front.isWhitespace && starts row.trimLeft "expand"

def any (row : Substring) :=
  selection row || defines row || applies row || invokes row

end Vive.Surface.Frame.FamilyDirective
