-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

namespace Vive.Surface.Frame.Logical.Rows

/-- A single ASCII punctuation byte. Longer spellings cannot be delimiters. -/
@[inline] def singleByte (word : String) : UInt8 :=
  if h : word.utf8ByteSize = 1 then word.getUtf8Byte 0 (by omega) else 0

/-- Only parentheses keep an ordinary expression open across physical rows.
    A token inside a string has its quotes, and comments produced no tokens. -/
@[inline] def depthAfter (word : String) (depth : Nat) :=
  let mark := singleByte word
  if mark == Lexer.ascii '(' then depth + 1 else if mark == Lexer.ascii ')' then depth - 1 else depth

/-- Folding a multi-line arithmetic placeholder removes its parentheses.
    The closing brace still belongs to the continuation. -/
@[inline] def continued (tokens : Array Token) (i : Nat) :=
  tokens[i-1]!.continuation?.any (fun p => p.1 == tokens[i]!.line)

/-- At top level a physical break ends the logical row unless the
    preceding word contains the parentheses that crossed it. -/
@[inline] def breakBefore (ts : Array Token) (i : Nat) :=
  ts[i]!.line != ts[i-1]!.line && !continued ts i

/-- Backticks protect the array constructor from template substitution. -/
@[inline] def arrayHead (word : String) := word == "array" || word == "`array`"

/-- End of a logical row. The flag selects rows that may need
    code or count resolution before quotes are removed. Sites stay on their authored
    physical lines for binding and diagnostics. -/
@[specialize] def scan (tokens : Array Token) (row : Nat) (codes : Bool) (pos : Nat) (qualified : Bool)
    (inside : Nat → Bool := fun i => i < tokens.size-1) (depth := 0) : Nat × Bool :=
  if h : pos < tokens.size ∧ inside pos then
    let tok := tokens[pos]
    if tok.line == row || depth != 0 || continued tokens pos then
      let word := tok.text
      let found := qualified || codes &&
        (word.front == '`' || arrayHead word && tokens[pos+1]?.any (·.text == "<") ||
          word.contains ':' && !(word matches ":" | ":="))
      scan tokens tok.line codes (pos+1) found inside (depthAfter tok.text depth)
    else (pos,qualified)
  else (pos,qualified)
termination_by tokens.size-pos

theorem scan_forward (tokens row codes pos qualified inside depth) :
    pos ≤ (scan tokens row codes pos qualified inside depth).1 := by
  rw [scan]
  split
  · dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ _) (scan_forward _ _ _ _ _ _ _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by tokens.size-pos

theorem scan_progress (active : pos+1 < tokens.size) :
    pos < (scan tokens tokens[pos].line codes pos false).1 := by
  rw [scan,dif_pos (by simp; omega)]
  simp only [beq_self_eq_true,Bool.true_or,↓reduceIte]
  exact scan_forward _ _ _ _ _ _ _

def stop (ts : Array Token) (i : Nat) (limit := ts.size-1) :=
  (scan ts ts[i]!.line false i false (fun j => j < limit)).1

/-- A replacement can span a physical break only inside the current
    logical row. Start at the nesting depth of the surrounding expression. -/
def reaches (ts : Array Token) (first last depth : Nat) :=
  ts[first]!.line == ts[last]!.line ||
    last < (scan ts ts[first]!.line false first false (fun i => i ≤ last) depth).1

theorem advance (inside : i < ts.size) (active : i < limit) : i < stop ts i limit := by
  rw [stop,scan,dif_pos ⟨inside,by simpa using active⟩,getElem!_pos ts i inside]
  simp only [beq_self_eq_true,Bool.true_or,↓reduceIte]
  exact scan_forward _ _ _ _ _ _ _

/-- Span of the more deeply indented rows following a directive. The
    indentation belongs to the first token of each logical row. -/
@[specialize] def untilColumn (ts : Array Token) (column : Nat → Nat) (pos : Nat) : Nat :=
  if live : pos+1 < ts.size then
    if ts[pos-1].line != ts[pos].line && ts[pos].column <= column pos then pos
    else
      have _step := advance (ts:=ts) (i:=pos) (limit:=ts.size-1) (by omega) (by omega)
      untilColumn ts column (stop ts pos)
  else pos
termination_by ts.size-pos
decreasing_by omega

theorem untilColumn_forward (ts column pos) : pos ≤ untilColumn ts column pos := by
  rw [untilColumn]
  split
  · split
    · exact Nat.le_refl _
    · have step := advance (ts:=ts) (i:=pos) (limit:=ts.size-1) (by omega) (by omega)
      exact Nat.le_trans (Nat.le_of_lt step) (untilColumn_forward ts column (stop ts pos))
  · exact Nat.le_refl _
termination_by ts.size-pos
decreasing_by omega

@[inline] def indented (ts : Array Token) (column pos : Nat) :=
  untilColumn ts (fun _ => column) pos

theorem indented_forward (ts column pos) : pos ≤ indented ts column pos :=
  untilColumn_forward ts (fun _ => column) pos

@[inline] def depthBefore (word : String) (depth : Nat) :=
  let mark := singleByte word
  if mark == Lexer.ascii ')' then depth + 1 else if mark == Lexer.ascii '(' then depth - 1 else depth

/-- Reverse search from the last token of a complete row. -/
def start (ts : Array Token) (i : Nat) (depth := 0) : Nat :=
  let t := ts[i]!
  let depth := depthBefore t.text depth
  if i > 0 && (depth != 0 || !breakBefore ts i) then start ts (i-1) depth else i
termination_by i
decreasing_by simp_all; omega

end Vive.Surface.Frame.Logical.Rows
