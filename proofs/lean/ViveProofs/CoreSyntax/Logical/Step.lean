-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import ViveProofs.CoreSyntax.File.Stream
import ViveProofs.CoreSyntax.Headers.Prefix.Word

/-! Recognize top-level rows in the lexical input to a declaration. -/
namespace ViveProofs.CoreSyntax.Logical
open Text (Suffix width window)
open Vive.Source.Rows (topLevel)

def Leading : List Char → Prop
  | [] => False
  | c :: _ => c.isWhitespace = false ∧ c ≠ '#'

private theorem lead (h : Suffix text i (part ++ rest)) :
    (let r := window text i part; !r.isEmpty && !r.front.isWhitespace && r.front != '#') = true ↔ Leading part := by
  cases part with
  | nil =>
    have empty : (window text i []).isEmpty := Text.window_empty.mpr rfl
    simp [Leading,empty]
  | cons c cs =>
    have nonempty : (window text i (c :: cs)).isEmpty = false := Bool.eq_false_iff.mpr (by simp)
    simp [Leading,h.front_window,nonempty]

def Prefix (pre : String) (xs : List Char) := ∃ tail, xs = pre.toList ++ tail

private theorem absent (h : Suffix text i (part ++ rest)) (pre : String) :
    (Vive.Source.RowHead.dropPrefix? (window text i part) pre).isNone ↔ ¬Prefix pre part := by
  rw [Prefix,←Headers.Prefix.match_iff h]
  simp

def Top (part : List Char) := Leading part ∧ ¬Prefix "/*" part ∧ ¬Prefix "//" part

theorem topLevel_iff (h : Suffix text i (part ++ rest)) : topLevel (window text i part) ↔ Top part := by
  rw [topLevel,Bool.and_eq_true,Bool.and_eq_true,lead h,absent h,absent h,and_assoc]
  rfl

end ViveProofs.CoreSyntax.Logical
