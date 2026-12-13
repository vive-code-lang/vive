-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Body.Rows
import ViveProofs.Parser.Terminal

/-! The bounded source interval supplied to a static declaration
    header. An opening bracket at the last token of the grouped header
    selects the first subsequent row beginning with a closing bracket. -/
namespace ViveProofs.Parser.Family
open Vive.Surface
open Frame.FamilyBody (next group groupEnd group_bounds)
open Frame.StaticBlock (closing)
open Grammar.Lexer (Scan lex_ok_iff)

def Scanned (path text : String) (line : Nat) (ts : Array Token) := Scan path (.atPosition line 1) text.toList (.ok ts.toList)

theorem scanned_iff : lex path text line = .ok ts ↔ Scanned path text line ts := lex_ok_iff

theorem Scanned.terminal (h : Scanned path text line ts) : Terminal ts := lex_terminal (scanned_iff.mpr h)

namespace Block

def source (lines : Array String) (start stop : Nat) := String.intercalate "\n" (lines.extract start stop).toList

def Opens (ts : Array Token) := ∃ last, ts[ts.size-2]? = some last ∧ last.text = "["

private theorem opens_iff {ts : Array Token} : ts[ts.size-2]?.any (·.text == "[") ↔ Opens ts := by
  unfold Opens
  cases ts[ts.size-2]? <;> simp

inductive Capture (path : String) (lines : Array String) (start : Nat) : Array Token → Nat → Prop
  | single (line : Scanned path (group lines start).2 (start+1) ts) (close : ¬Opens ts) : Capture path lines start ts (group lines start).1
  | table (line : Scanned path (group lines start).2 (start+1) initial) (open_ : Opens initial)
      (cut : Body.Until lines closing (group lines start).1 last) (live : last < lines.size)
      (full : Scanned path (source lines start (last+1)) (start+1) ts) : Capture path lines start ts (last+1)

theorem capture_iff (live : start < lines.size) :
    Frame.StaticBlock.header path lines start = .ok (ts,first) ↔ Capture path lines start ts first := by
  unfold Frame.StaticBlock.header
  constructor
  · intro ok
    simp only [bind,Except.bind,pure,Except.pure] at ok
    cases scan : lex path (group lines start).2 (start+1) with
    | error => simp [scan] at ok
    | ok initial =>
      have line := scanned_iff.mp scan
      simp only [scan] at ok
      by_cases more : initial[initial.size-2]?.any (·.text == "[")
      · have cut := Body.until_next lines closing (group lines start).1
        have last := cut.within (group_bounds live).2
        simp only [more,↓reduceIte,beq_iff_eq] at ok
        split at ok
        · contradiction
        next inside =>
          cases full : lex path (source lines start (Frame.FamilyBody.next lines closing (group lines start).1+1)) (start+1) with
          | error => unfold source at full; simp only [full] at ok; contradiction
          | ok tokens =>
            have read := scanned_iff.mp full
            unfold source at full
            simp only [full,Except.ok.injEq,Prod.mk.injEq] at ok
            obtain ⟨rfl,rfl⟩ := ok
            exact .table line (opens_iff.mp more) cut (by omega) read
      · simp only [more,↓reduceIte,Except.ok.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact .single line (mt opens_iff.mpr more)
  · intro h
    cases h with
    | single line close =>
      simp only [scanned_iff.mpr line,bind,Except.bind,opens_iff,close,↓reduceIte]; rfl
    | table line open_ cut valid full =>
      unfold source at full
      simp only [scanned_iff.mpr line,bind,Except.bind,opens_iff,open_,↓reduceIte,
        Body.next_iff.mpr cut,beq_iff_eq,Nat.ne_of_lt valid,scanned_iff.mpr full]; rfl

theorem Capture.range (h : Capture path lines start ts first) (live : start < lines.size) :
    start < first ∧ first ≤ lines.size := by
  have first_ := group_bounds live
  cases h with
  | single _ _ => omega
  | table _ _ cut _ _ => have := cut.order; omega

theorem Capture.scan (h : Capture path lines start ts first) (live : start < lines.size) :
    Scanned path (source lines start first) (start+1) ts := by
  cases h with
  | single line _ =>
    change Scanned path (String.intercalate "\n" (lines.extract start (groupEnd lines start)).toList) (start+1) ts
    rw [←Body.group_text live]
    exact line
  | table _ _ _ _ full => exact full

end Block

end ViveProofs.Parser.Family
