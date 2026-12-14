-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Text.Escape
import ViveProofs.Text.Scan

namespace ViveProofs.Text

private theorem empty {s : String} (h : s.isEmpty) : s = "" := by
  rw [←Bool.not_eq_false,filled] at h
  exact congrArg String.mk (Decidable.not_not.mp h)

theorem appendPlain (out text : String) : Vive.Text.appendPlain out text = out ++ text := by
  unfold Vive.Text.appendPlain
  split
  · simp [empty ‹out.isEmpty›]
  · rfl

variable {append : String → Char → String} {plain : Char → Bool} {escape : Char → List Char}
  (shape : ∀ out c, (append out c).data = out.data ++ escape c)
  (keep : ∀ c, plain c → escape c = [c])

include shape in
private theorem folded (xs : List Char) (out : String) :
    (xs.foldl append out).data = out.data ++ xs.flatMap escape := by
  induction xs generalizing out with
  | nil => simp
  | cons c cs ih => simp [ih,shape,List.append_assoc]

include keep in
private theorem verbatim (xs : List Char) (all : ∀ c ∈ xs, plain c) : xs.flatMap escape = xs := by
  rw [List.flatMap_def,List.map_congr_left (fun c h => keep c (all c h)),←List.flatMap_def]
  exact List.flatMap_singleton' xs

include shape keep in
/-- Copying a plain prefix preserves the expansion of the complete input. -/
theorem escaped (out text : String) :
    (Vive.Text.appendEscaped plain append out text).data = out.data ++ text.data.flatMap escape := by
  unfold Vive.Text.appendEscaped
  split
  · rename_i h; simp [empty h]
  let first : String.Pos := ⟨Vive.Text.scan text plain⟩
  simp only [appendPlain]
  split
  · rw [String.foldl,Suffix.foldl (i := 0) (Suffix.start text),folded shape]
    rfl
  split
  · rename_i eq
    have all := (Suffix.start text).scan_all.mp (String.Pos.mk.inj (beq_iff_eq.mp eq))
    rw [String.data_append,verbatim keep text.data all]
  let left := text.toList.takeWhile plain
  let right := text.toList.dropWhile plain
  have stopped : first = ⟨width left⟩ := by simp [first,left,(Suffix.start text).scan]
  have join : left ++ right = text.data := by simp [left,right]
  have both : Suffix text 0 (left ++ right) := join ▸ Suffix.start text
  have before : text.extract 0 first = String.mk left := by rw [stopped]; simpa using both.extract
  have rest : Suffix text first.byteIdx right := by simpa [stopped] using both.advance
  change (String.foldlAux append text text.endPos first _).data = _
  rw [before,rest.foldl,folded shape,String.data_append,←join,List.flatMap_append,verbatim keep left,List.append_assoc]
  exact List.all_eq_true.mp List.all_takeWhile

end ViveProofs.Text
