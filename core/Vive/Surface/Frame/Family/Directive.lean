-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

/-! Identify declaration families and fragment calls before the
    compiler selects a module reader. A keyword followed by a name
    has intervening whitespace or a block comment. The binder of a
    static selection can begin immediately after 'for'. -/
namespace Vive.Surface.Frame.FamilyDirective

def gap (tail : Substring) :=
  (!tail.isEmpty && tail.front.isWhitespace) || (tail.dropPrefix? "/*".toSubstring).isSome

def after (row : Substring) (name : String) := (row.dropPrefix? name.toSubstring).filter gap

def starts (row : Substring) (name : String) := (after row name).isSome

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

def control (row : Substring) :=
  let key := keyword? row
  key == some "for" || staged key

def pair (row : Substring) (first second : String) :=
  (after row first).any fun tail =>
    (nextWord tail.str tail.stopPos.byteIdx tail.startPos.byteIdx).toOption.join == some second

def assembly (row : Substring) := pair row "asm" "fragment"
def applies (row : Substring) := starts row "instantiate" || pair row "defaults" ".."

def statement (row : Substring) := starts row "fragment" || assembly row
def defines (row : Substring) := starts row "family" || statement row

def invokes (row : Substring) := row.front.isWhitespace && starts row.trimLeft "expand"

def any (row : Substring) :=
  selection row || defines row || applies row || invokes row

end Vive.Surface.Frame.FamilyDirective
