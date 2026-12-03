-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Debug.Rendering
import ViveProofs.Text.Join
import ViveProofs.Text.Replace

/-! A statement may contribute several physical C lines. Each one
    is immediately preceded by a copy of the same source directive. -/
namespace ViveProofs.Diagnostics.Debug.Rendering
open Vive.C ViveProofs.Text

private theorem absent (s : String) (c : Char) (h : s.contains c = false) : c ∉ s.data := by
  have fn : (fun x : Char => !!(x == c)) = (· == c) := by funext x; simp
  have pred := (Suffix.start s).all (fun x => !(x == c))
  rw [fn] at pred
  have k := pred.mp h
  intro found
  have no := k c found
  simp at no

private theorem repeat_at (marker : String) (enabled : marker.isEmpty = false) (code : String) :
    (Statement.continueAt marker code).data = substitute '\n' ('\n' :: marker.data ++ ['\n']) code.data := by
  unfold Statement.continueAt
  cases yes : code.contains '\n'
  · simp [enabled,substitute_absent (absent code _ yes)]
  · simp only [enabled,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
    simp only [show "\n" = String.singleton '\n' from rfl,replace_scalar,String.data_append]
    rfl

def markedLine (marker row : String) := marker ++ "\n" ++ row

private theorem sub_append (left right : List Char) :
    substitute c add (left++right) = substitute c add left ++ substitute c add right := by
  simp [substitute]

private theorem assembled (head : String) (rows : Delimited '\n' xs fields) :
    (String.intercalate "\n" (fields.map (markedLine head))).data =
      head.data ++ ['\n'] ++ substitute '\n' ('\n' :: head.data ++ ['\n']) xs := by
  induction rows with
  | last plain => simp [String.intercalate,String.intercalate.go,markedLine,String.data_append,substitute_absent plain]
  | more plain tail ih =>
    rw [List.map_cons,intercalate_cons _ _ _ (by simpa using tail.nonempty)]
    simp [String.data_append,markedLine,sub_append,substitute_absent plain,ih]

/-- Exact physical lines emitted for the literal text of an instruction. -/
theorem locateText (marker : String) (enabled : marker.isEmpty = false) (code : String) :
    Statement.locateText marker code =
      String.intercalate "\n" ((code.splitOn "\n").map (markedLine marker)) := by
  apply String.ext
  have rows := assembled marker ((splitOn_iff code '\n').mp rfl)
  change (String.intercalate "\n" ((code.splitOn "\n").map (markedLine marker))).data = _ at rows
  rw [rows]
  simp [Statement.locateText,enabled,String.data_append,repeat_at _ enabled]

theorem Displayed.lines (seen : Displayed uses marker (.text code) out) (enabled : marker.isEmpty = false) :
    ∃ before after, out = before ++ "\n" ++
      String.intercalate "\n" ((code.splitOn "\n").map (markedLine marker)) ++ after := by
  obtain ⟨scope,pre,post,msg⟩ := seen
  refine ⟨pre,post,?_⟩
  rw [msg,←locateText marker enabled]
  simp [Statement.write,Statement.locateText,enabled,String.append_assoc]

end ViveProofs.Diagnostics.Debug.Rendering
