-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Comments.Inspection

/-! Count rows joined by Surface block comments. Scan maximal spans
    until the next exposed LF; all LF characters within those spans
    belong to the current logical row. -/
namespace ViveProofs.CoreSyntax.Comments
open Grammar.Lexer (select Longest Missing)
open Vive.Surface.Lexer (LineInfo)

inductive Joined : List Char → Option Nat → Prop where
  | eof : Joined [] (some 0)
  | lf : Joined ('\n'::tail) (some 0)
  | fail (other : c ≠ '\n') (miss : Missing ((select c cs).form c) (c::cs)) : Joined (c::cs) none
  | more (other : c ≠ '\n') (best : Longest ((select c cs).form c) (c::cs) piece rest)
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

end ViveProofs.CoreSyntax.Comments
