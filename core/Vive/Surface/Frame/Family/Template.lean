-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.TypeGroups
import Vive.Surface.Lexer
import Vive.Surface.Frame.Family.Private

/-! Rejoin lexically adjacent pieces of interpolated names before
    expanding static family rows. The leading token supplies the
    source site for each resulting template token. -/
namespace Vive.Surface.Frame

/-- Locate the matched delimiter of a selected operand or grouped
    bound. The enclosing reader determines the logical row. -/
def elementEnd? (ts : Array Token) (i : Nat) (closing : List String) : Option Nat :=
  if h : i < ts.size then
    let t := ts[i]
    match t.text with
    | "(" => elementEnd? ts (i+1) (")" :: closing)
    | "[" => elementEnd? ts (i+1) ("]" :: closing)
    | ")" | "]" =>
      if closing.head? != some t.text then none
      else if closing.tail.isEmpty then some i
      else elementEnd? ts (i+1) closing.tail
    | _ => elementEnd? ts (i+1) closing
  else none
termination_by ts.size-i

namespace Template

/-- End of a bracketed static selector. An indexed cell can itself
    contain brackets. A missing close leaves the diagnostic to the parser. -/
def bracketEnd (ts : Array Token) (i depth : Nat) : Nat :=
  if h : i+1 < ts.size then
    let word := ts[i].text
    if word == "]" && depth <= 1 then i+1 else
    let next := if word == "[" then depth+1 else if word == "]" then depth-1 else depth
    bracketEnd ts (i+1) next
  else ts.size
termination_by ts.size-i

theorem bracket_bounds (ts : Array Token) (i depth : Nat) (live : i < ts.size) :
    i < bracketEnd ts i depth ∧ bracketEnd ts i depth ≤ ts.size := by
  rw [bracketEnd]
  split
  · dsimp only
    split
    · omega
    · let word := ts[i].text
      let next := if word == "[" then depth+1 else if word == "]" then depth-1 else depth
      have h := bracket_bounds ts (i+1) next (by omega)
      exact ⟨Nat.lt_trans (by omega) h.1,h.2⟩
  · omega
termination_by ts.size-i

def nameChar (c : Char) := c.isAlphanum || c == '_'

@[inline] def adjacent (ts : Array Token) (i : Nat) :=
  ts[i+1]?.any fun t => t.line == ts[i]!.line && t.column == ts[i]!.endColumn

def holeName (word : String) :=
  if word.front == '`' then Identifier.valid (Source.memberName word) true
  else Identifier.valid word

def hole (ts : Array Token) (i : Nat) :=
  ts[i]!.text == "{" && adjacent ts i && holeName ts[i+1]!.text &&
    adjacent ts (i+1) && ts[i+2]!.text == "}"

/-- A quoted input can fill a hole inside a longer name. -/
def suppliedQuote (t : Token) :=
  (t.role matches .composed _ | .privateWord ..) && t.text.front == '`'

def selection (ts : Array Token) (i : Nat) := hole ts i || suppliedQuote ts[i]!

/-- Adjacent pieces include private spellings passed by another template. -/
@[inline] def namePart (accepts : String → Bool) (t : Token) :=
  accepts t.text ||
    (t.role matches .composed _ | .spelling _) && accepts (t.text.replace Identifier.privatePrefix "") ||
    (nameChar t.text.front || t.text.front == '{') && t.text.length > 1 && t.text.contains '{'

def starts (ts : Array Token) (i : Nat) :=
  selection ts i || (adjacent ts i && selection ts (i+1) && namePart placeName ts[i]!)

def follows (ts : Array Token) (i : Nat) :=
  adjacent ts (i-1) && (selection ts i || namePart (·.toSubstring.all nameChar) ts[i]!)

@[inline] def piece (ts : Array Token) (i : Nat) (out : String) (word : String → String) :=
  if hole ts i then (i+3,out ++ word ("{" ++ ts[i+1]!.text ++ "}"))
  else (i+1,out ++ word ts[i]!.text)

theorem piece_progress : i < (piece ts i out word).1 := by unfold piece; split <;> simp

@[specialize] def gather (ts : Array Token) (i : Nat) (out : String) (word : String → String := id) : Nat × String :=
  if i < ts.size then
    let part := piece ts i out word
    if follows ts part.1 then gather ts part.1 part.2 word else part
  else (i,out)
termination_by ts.size-i
decreasing_by have := piece_progress (ts:=ts) (i:=i) (out:=out) (word:=word); omega

theorem gather_forward (ts) (i) (out) (word : String → String := id) : i ≤ (gather ts i out word).1 := by
  rw [gather]
  split
  · dsimp only
    have advance := piece_progress (ts:=ts) (i:=i) (out:=out) (word:=word)
    split
    · exact Nat.le_trans (Nat.le_of_lt advance) (gather_forward _ _ _ word)
    · exact Nat.le_of_lt advance
  · exact Nat.le_refl _
termination_by ts.size-i

/-- A forwarded hole can occupy a suffix or an interior piece. Its
    private marks count expanded characters from the start of that piece. -/
private def joinedMarks (ts : Array Token) (i stop : Nat) : LocalMarks := Id.run do
  let mut marks := []
  let mut offset := 0
  for j in [i:stop] do
    let t := ts[j]!
    if let .composed parts := t.role then
      for (p,m) in parts do marks := (offset+p,m) :: marks
    else if t.role matches .spelling _ then
      marks := (offset,⟨t.text.length,none⟩) :: marks
    else if let .privateWord key _ := t.role then
      if suppliedQuote t then marks := (offset,⟨t.text.length,some key⟩) :: marks
    offset := offset + t.text.length
  return marks.reverse

/-- A lone hole carries its mark on its opening brace. -/
def joinedRole (ts : Array Token) (i stop : Nat) :=
  if stop ≤ i+1 || (stop == i+3 && hole ts i) then ts[i]!.role else
    let marks := joinedMarks ts i stop
    if marks.isEmpty then ts[i]!.role else .composed marks

@[inline] def entry (ts : Array Token) (i : Nat) :=
  let head := ts[i]!
  if starts ts i then
    let name := gather ts i ""
    (name.1,{head with text := name.2, role := joinedRole ts i name.1,
                       lexical := head.lexical && name.1 == i+1, width := head.widthThrough ts[name.1-1]!})
  else (i+1,head)

theorem progress (live : i < ts.size) : i < (entry ts i).1 := by
  simp only [entry]
  split
  · rw [gather,if_pos live]
    dsimp only
    have advance := piece_progress (ts:=ts) (i:=i) (out:="") (word:=id)
    split
    · exact Nat.lt_of_lt_of_le advance (gather_forward _ _ _)
    · exact advance
  · exact Nat.lt_succ_self i

def walk (ts : Array Token) (i : Nat) (out : Array Token) : Array Token :=
  if _live : i < ts.size then
    let next := entry ts i
    walk ts next.1 (out.push next.2)
  else out
termination_by ts.size-i
decreasing_by have := progress _live; omega

theorem capacity (ts) (i) (out) : (walk ts i out).size ≤ out.size + (ts.size-i) := by
  rw [walk]
  split
  · rename_i live
    dsimp only
    have advance := progress live
    have rest := capacity ts (entry ts i).1 (out.push (entry ts i).2)
    rw [Array.size_push] at rest
    omega
  · omega
termination_by ts.size-i

end Template

/-- Rejoin template names once while column distances still refer
    to the spelling of the original constituent tokens. -/
def rowTemplate (ts : Array Token) :=
  if ts.any (fun t => t.text == "{" || Template.suppliedQuote t) then Template.walk ts 0 (Array.mkEmpty ts.size) else ts

theorem rowTemplate_size (ts : Array Token) : (rowTemplate ts).size ≤ ts.size := by
  unfold rowTemplate
  split
  · simpa using Template.capacity ts 0 #[]
  · exact Nat.le_refl _

end Vive.Surface.Frame
