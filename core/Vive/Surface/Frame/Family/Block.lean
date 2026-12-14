-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Group
import Vive.Surface.Frame.Family.Header
import Vive.Source.Comments
import Vive.Source.AssemblyText
import Vive.Surface.Frame.Family.Workers

/-! The first content row sets the template margin. Within parentheses
    any indentation is legal. Keep physical ordinals for all rows. -/
namespace Vive.Surface.Frame

structure FamilyBody where
  first : Nat
  stop : Nat
  indent : Nat
  rows : Array String
  literal : Source.AssemblyText.Literals rows := ⟨_,rfl⟩
  workers : Thunk WorkerSites := .mk fun _ => WorkerSites.declarations rows

namespace FamilyBody

def make (first stop indent : Nat) (rows : Array String) : FamilyBody := {first,stop,indent,rows}

@[inline] def note (line : String) :=
  let text := line.toSubstring.trimLeft
  text.front == '#' || (Source.RowHead.dropPrefix? text "//").isSome

def content (line : String) := !line.toSubstring.trimLeft.isEmpty && !note line

def margin (line : String) := !line.front.isWhitespace && !line.toSubstring.trimLeft.isEmpty

/-- Whitespace occupies one byte per scalar. The prefix ends at the
    first non-space, so counting indentation never copies the rest of the row. -/
def padding (line : String) := Source.AssemblyText.width line.toSubstring

def after (line : String) (depth : Nat) :=
  if content line then Source.Rows.nesting line.toSubstring depth else depth

@[specialize] def seek (lines : Array String) (p : String → Bool) (step : String → Nat → Nat)
    (i depth : Nat) : Nat :=
  if h : i < lines.size then
    if depth == 0 && p lines[i] then i else seek lines p step (i+1) (step lines[i] depth)
  else i
termination_by lines.size - i

theorem seek_bounds (lines : Array String) (p step) (i d : Nat) :
    i ≤ seek lines p step i d ∧ (i ≤ lines.size → seek lines p step i d ≤ lines.size) := by
  rw [seek]
  split
  next live =>
    split
    · omega
    · obtain ⟨lo,hi⟩ := seek_bounds lines p step (i+1) (step lines[i] d)
      have := hi live
      omega
  · omega
termination_by lines.size-i

@[inline] def next (lines : Array String) (p : String → Bool) (i : Nat) :=
  seek lines p (fun _ _ => 0) i 0

theorem next_ge (lines : Array String) (p : String → Bool) (i : Nat) : i ≤ next lines p i := (seek_bounds ..).1

/-- Only the starting rows of logical groups are indentation boundaries. -/
@[inline] def nextStart (lines : Array String) (p : String → Bool) (i : Nat) (depth := 0) :=
  seek lines p after i depth

/-- An active source group or an assembly clause at its authored margin. -/
abbrev Layout := Source.AssemblyText.Scope

abbrev Layout.start (asm : Bool) : Layout := Source.AssemblyText.Scope.start asm

def Layout.advance (s : Layout) (line : String) : Layout :=
  if !content line then s else s.next line.toSubstring

/-- Attached notes cannot change a group's depth or assembly margin. -/
def boundary (lines : Array String) (i : Nat) (s : Layout) : Nat × Nat :=
  if h : i < lines.size then
    let line := lines[i]
    if s.depth == 0 && margin line then
      if note line then
        let resume := next lines content (i+1)
        if lines[resume]?.any (·.front.isWhitespace) then boundary lines resume s else (i,0)
      else (i,0)
    else boundary lines (i+1) (s.advance line)
  else (i,s.depth)
termination_by lines.size - i
decreasing_by
  all_goals have := next_ge lines content (i+1); omega

def limit (lines : Array String) (first : Nat) (asm := false) := (boundary lines first (.start asm)).1

@[specialize] def locate (lines : Array String) (p : String → Bool) (i : Nat) (s : Layout) : Nat :=
  if h : i < lines.size then
    if s.depth == 0 && p lines[i] then i else locate lines p (i+1) (s.advance lines[i])
  else i
termination_by lines.size - i

/-- Check possible violations only at the starts of groups. -/
@[specialize] def firstStart? (lines : Array String) (p : String → Bool) (asm := false) : Option Nat :=
  if lines.any p then
    let n := locate lines p 0 (.start asm)
    if n < lines.size then some n else none
  else none

/-- Deindentation may truncate a note's marker or move a Surface
    comment to the left margin of emitted Core. Keep its width. -/
def visible (indent : Nat) (line : String) :=
  if !note line then line else
    let pad := padding line
    if pad < indent || (pad == indent && line.toSubstring.trimLeft.front == '/') then
      Source.Comments.blanks line
    else line

/-- On failure, locate the row that began the unfinished group. -/
def opening (rows : Array String) (asm : Bool) : Nat := Id.run do
  let mut state := Layout.start asm
  let mut start := 0
  for i in [:rows.size] do
    if state.depth == 0 then start := i
    state := state.advance rows[i]!
  return start

def read (path : String) (lines : Array String) (first : Nat) (asm := false) : Except String FamilyBody := do
  let edge := boundary lines first (.start asm)
  let stop := edge.1
  let rows := lines.extract first stop
  let some initial := rows.find? content
    | failAt path (Site.atPosition (first+1) 1) "S_SYNTAX" "empty declaration family"
  let indent := padding initial
  if let some j := firstStart? rows (fun line => padding line < indent && content line) asm then
    failAt path (Site.atPosition (first+1+j) 1) "S_SYNTAX" "inconsistent family indentation"
  if edge.2 != 0 then
    failAt path (Site.atPosition (first+1+opening rows asm) 1) "S_SYNTAX" "unterminated parenthesized family row"
  return make first stop indent (rows.map (visible indent))

end FamilyBody

structure StaticBlock where
  family : Family
  body : FamilyBody

namespace StaticBlock

def closing (line : String) := line.trimLeft.startsWith "]"

def header (path : String) (lines : Array String) (start : Nat) : Except String (Array Token × Nat) := do
  let number := start+1
  let head := FamilyBody.group lines start
  let tokens ← lex path head.2 number
  unless tokens[tokens.size-2]?.any (·.text == "[") do return (tokens,head.1)
  let stop := FamilyBody.next lines closing head.1
  if stop == lines.size then failAt path (Site.atPosition number 1) "S_SYNTAX" "unterminated family rows"
  let text := String.intercalate "\n" (lines.extract start (stop+1)).toList
  return (← lex path text number,stop+1)

def read (path : String) (lines : Array String) (start : Nat)
    (scope : Option Family.Scope := none) : Except String StaticBlock := do
  let (tokens,first) ← header path lines start
  let (f,_) ← Pass.finish (familyHeader scope <* Surface.expect "<eof>") {path,tokens}
  return ⟨f,← FamilyBody.read path lines first⟩

end StaticBlock
end Vive.Surface.Frame
