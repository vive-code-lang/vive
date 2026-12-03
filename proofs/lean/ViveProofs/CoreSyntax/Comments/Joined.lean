-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Opener
import ViveProofs.Grammar.Lexer.Transition
import ViveProofs.Text.Window

/-! Count rows joined by Surface block comments. Scan maximal spans
    until the next exposed LF; all LF characters within those spans
    belong to the current logical row. -/
namespace ViveProofs.CoreSyntax.Comments
open Grammar.Lexer (select Longest Missing)
open Text (Suffix width window)
open Vive.Surface.Lexer (continued joinedRows)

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

private theorem scanned (h : Suffix s pos src) (line col : Nat) :
    ∃ n, Joined src n ∧ (joinedRows s pos line col).toOption = n.map (line + ·) := by
  cases src with
  | nil => rw [joinedRows,dif_neg (by rw [h.empty]; omega)]; exact ⟨_,.eof,rfl⟩
  | cons c cs =>
    rw [joinedRows,dif_pos h.inside,h.getByte]
    have lf := Grammar.Lexer.lead_eq (c := c) (d := '\n') (by decide)
    simp only [beq_iff_eq,lf]
    by_cases e : c = '\n'
    · subst c; rw [if_pos rfl]; exact ⟨_,.lf,rfl⟩
    rw [if_neg e]
    let k : Grammar.Lexer.Continue Nat := fun pos l c _ => joinedRows s pos l c
    rcases Grammar.Lexer.scanStep_effect (path := "") (mode := true) (line := line) (col := col) h k with
      ⟨miss,fail⟩ | ⟨piece,rest,best,live,eq⟩
    · rw [fail]; exact ⟨_,.fail e miss,rfl⟩
    · rw [eq,Grammar.Lexer.resumed]
      let after := Grammar.Lexer.advance (.atPosition line col) piece
      obtain ⟨n,tail,next⟩ := scanned (Suffix.advance (best.split ▸ h)) after.line after.column
      refine ⟨_,.more e best live tail,?_⟩
      change (joinedRows s (pos+width piece) after.line after.column).toOption = _
      rw [next]
      cases n
      · rfl
      · simp [after,Grammar.Lexer.advance_line,Vive.Surface.Site.atPosition,Nat.add_assoc]
termination_by src.length
decreasing_by
  have eq := congrArg List.length best.split
  have len := List.length_pos_iff.mpr live
  simp only [List.length_append] at eq
  subst_vars
  omega

theorem joinedRows_iff (h : Suffix s pos src) : (joinedRows s pos 0 col).toOption = out ↔ Joined src out := by
  obtain ⟨n,t,run⟩ := scanned h 0 col
  have same : (joinedRows s pos 0 col).toOption = n := by rw [run]; cases n <;> simp
  rw [same]
  exact ⟨fun e => e ▸ t,t.unique⟩

def Extra (part rest : List Char) (n : Nat) :=
  (¬Opener part ∧ n = 0) ∨ (Opener part ∧ ∃ result, Joined (part ++ rest) result ∧ result.getD 0 = n)

theorem continued_iff (h : Suffix s i (part ++ rest)) : continued (window s i part) = n ↔ Extra part rest n := by
  have joined := (joinedRows_iff (col := 1) h).mp rfl
  unfold continued Extra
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
