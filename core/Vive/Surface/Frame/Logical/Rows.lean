-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer

namespace Vive.Surface.Frame.Logical.Rows

/-- Only parentheses keep an ordinary expression open across physical rows.
    A token inside a string has its quotes, and comments produced no tokens. -/
@[inline] def depthAfter (word : String) (depth : Nat) :=
  if word == "(" then depth + 1 else if word == ")" then depth - 1 else depth

/-- End of a logical row. The flag records a possible qualified code
    spelling in its complete set of operands. Sites stay on their authored
    physical lines for binding and diagnostics. -/
@[specialize] def scan (tokens : Array Token) (row : Nat) (codes : Bool) (pos : Nat) (qualified : Bool)
    (inside : Nat → Bool := fun i => i < tokens.size-1) (depth := 0) : Nat × Bool :=
  if h : pos < tokens.size ∧ inside pos then
    let tok := tokens[pos]
    if tok.line == row || depth != 0 then
      let found := if codes && !qualified then
        if tok.text == ":" then tokens[pos+1]!.text == ":" else tok.text.contains ':'
      else qualified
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

theorem advance (inside : i < ts.size) (active : i < limit) : i < stop ts i limit := by
  rw [stop,scan,dif_pos ⟨inside,by simpa using active⟩,getElem!_pos ts i inside]
  simp only [beq_self_eq_true,Bool.true_or,↓reduceIte]
  exact scan_forward _ _ _ _ _ _ _

/-- Span of the more deeply indented rows following a directive. The
    indentation belongs to the first token of each logical row. -/
def indented (ts : Array Token) (column pos : Nat) : Nat :=
  if live : pos+1 < ts.size then
    if ts[pos-1].line != ts[pos].line && ts[pos].column <= column then pos
    else
      have _step := advance (ts:=ts) (i:=pos) (limit:=ts.size-1) (by omega) (by omega)
      indented ts column (stop ts pos)
  else pos
termination_by ts.size-pos
decreasing_by omega

theorem indented_forward (ts column pos) : pos ≤ indented ts column pos := by
  rw [indented]
  split
  · split
    · exact Nat.le_refl _
    · have step := advance (ts:=ts) (i:=pos) (limit:=ts.size-1) (by omega) (by omega)
      exact Nat.le_trans (Nat.le_of_lt step) (indented_forward ts column (stop ts pos))
  · exact Nat.le_refl _
termination_by ts.size-pos
decreasing_by omega

@[inline] def depthBefore (word : String) (depth : Nat) :=
  if word == ")" then depth + 1 else if word == "(" then depth - 1 else depth

/-- Reverse search from the last token of a complete row. -/
def start (ts : Array Token) (i : Nat) (depth := 0) : Nat :=
  let t := ts[i]!
  let depth := depthBefore t.text depth
  if i > 0 && (depth != 0 || ts[i-1]!.line == t.line) then start ts (i-1) depth else i
termination_by i
decreasing_by simp_all; omega

end Vive.Surface.Frame.Logical.Rows
