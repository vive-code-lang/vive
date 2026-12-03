-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Inspection

/-! Count rows joined by Surface block comments. Scan maximal spans
    until the next exposed LF; all LF characters within those spans
    belong to the current logical row. -/
namespace ViveProofs.CoreSyntax.Comments
open Grammar.Lexer (select Longest Missing)
open Text (Suffix width window)
open Vive.Surface.Lexer (continued joinedRows inspectLine lineInfo LineInfo mayOpenBlock)

inductive Joined : List Char → Option Nat → Prop where
  | eof : Joined [] (some 0)
  | lf : Joined ('\n'::tail) (some 0)
  | fail (other : c ≠ '\n') (miss : Missing ((select true c cs).form true c) (c::cs)) : Joined (c::cs) none
  | more (other : c ≠ '\n') (best : Longest ((select true c cs).form true c) (c::cs) piece rest)
      (live : piece ≠ []) (next : Joined rest n) : Joined (c::cs) (n.map (piece.count '\n' + ·))

theorem Joined.unique (x : Joined src a) (y : Joined src b) : a = b := by
  induction x generalizing b with
  | eof => cases y; rfl
  | lf => cases y <;> first | rfl | contradiction
  | fail _ miss =>
    cases y with
    | lf => contradiction
    | fail => rfl
    | more _ best => exact (best.exists miss).elim
  | more _ best _ _ ih =>
    cases y with
    | lf => contradiction
    | fail _ miss => exact (best.exists miss).elim
    | more _ picked _ run =>
      obtain ⟨rfl,rfl⟩ := best.unique picked
      rw [ih run]

theorem Inspection.rows (h : Inspection src pos info result) :
    ∃ n, Joined src n ∧ result.map LineInfo.count = n.map (info.count + ·) := by
  induction h with
  | eof => exact ⟨_,.eof,rfl⟩
  | lf => exact ⟨_,.lf,rfl⟩
  | fail e miss => exact ⟨_,.fail e miss,rfl⟩
  | more e best live _ ih =>
    obtain ⟨n,next_,eq⟩ := ih
    refine ⟨_,.more e best live next_,?_⟩
    rw [eq]
    cases n <;> simp [included,Nat.add_assoc]

private theorem scanned (h : Suffix s pos src) (line col : Nat) :
    ∃ n, Joined src n ∧ (joinedRows s pos line col).toOption = n.map (line + ·) := by
  have summary := (inspectLine_iff (col:=col) (init:={count:=line}) h).mp rfl
  obtain ⟨_,joined,eq⟩ := summary.rows
  refine ⟨_,joined,?_⟩
  unfold joinedRows
  rw [←eq]
  cases inspectLine s pos col {count:=line} <;> rfl

theorem joinedRows_iff (h : Suffix s pos src) : (joinedRows s pos 0 col).toOption = out ↔ Joined src out := by
  obtain ⟨n,t,run⟩ := scanned h 0 col
  have same : (joinedRows s pos 0 col).toOption = n := by rw [run]; cases n <;> simp
  rw [same]
  exact ⟨fun e => e ▸ t,t.unique⟩

def Extra (part rest : List Char) (n : Nat) :=
  (¬Opener part ∧ n = 0) ∨ (Opener part ∧ ∃ result, Joined (part ++ rest) result ∧ result.getD 0 = n)

private theorem counted (r : Substring) :
    continued r = if mayOpenBlock r.str r.startPos.byteIdx r.stopPos.byteIdx then
      (joinedRows r.str r.startPos.byteIdx 0 1).toOption.getD 0 else 0 := by
  unfold continued lineInfo joinedRows
  simp only [Bool.false_or]
  split
  · cases inspectLine r.str r.startPos.byteIdx 1 {} <;> rfl
  · rfl

theorem continued_iff (h : Suffix s i (part ++ rest)) : continued (window s i part) = n ↔ Extra part rest n := by
  have joined := (joinedRows_iff (col := 1) h).mp rfl
  rw [counted]
  unfold Extra
  simp only [window,mayOpenBlock_iff h]
  by_cases has : Opener part
  · rw [if_pos ((mayOpenBlock_iff h).mpr has)]
    constructor
    · exact fun eq => .inr ⟨has,_,joined,eq⟩
    · rintro (⟨no,_⟩ | ⟨_,x,run,eq⟩)
      · contradiction
      · rw [joined.unique run,eq]
  · rw [if_neg (mt (mayOpenBlock_iff h).mp has)]
    simp [has,eq_comm]

theorem Extra.exists (part rest : List Char) : ∃ n, Extra part rest n := by
  have src : Suffix (String.mk (part ++ rest)) 0 (part ++ rest) := Suffix.start _
  exact ⟨_,(continued_iff src).mp rfl⟩

end ViveProofs.CoreSyntax.Comments
