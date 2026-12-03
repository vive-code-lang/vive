-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Trim

namespace ViveProofs.Text

def squeeze (xs : List Char) := xs.filter (!·.isWhitespace)
def compact (s : String) := String.mk (squeeze s.toList)

private theorem squeeze_left (xs : List Char) : squeeze (xs.dropWhile Char.isWhitespace) = squeeze xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.isWhitespace
    · simp [h]
    · simp only [List.dropWhile_cons_of_pos h,ih]
      simp [squeeze,h]

@[simp] theorem squeeze_strip (xs : List Char) : squeeze (strip xs) = squeeze xs := by
  have rev (as : List Char) : squeeze as.reverse = (squeeze as).reverse := List.filter_reverse
  rw [strip,dropEnd,rev,squeeze_left,rev,List.reverse_reverse,squeeze_left]

@[simp] theorem squeeze_append (xs ys : List Char) : squeeze (xs ++ ys) = squeeze xs ++ squeeze ys :=
  List.filter_append ..

theorem compact_eq (s : String) (keep : ∀ c ∈ s.toList, c.isWhitespace = false) : compact s = s := by
  apply String.ext
  change s.toList.filter _ = s.toList
  exact List.filter_eq_self.mpr fun c m => by simp [keep c m]

@[simp] theorem compact_append (a b : String) : compact (a ++ b) = compact a ++ compact b :=
  congrArg String.mk (squeeze_append ..)

@[simp] theorem compact_trim (s : String) : compact s.trim = compact s := by
  rw [trim]
  exact congrArg String.mk (squeeze_strip ..)

private theorem mem_drop (mem : x ∈ List.dropWhile Char.isWhitespace xs) : x ∈ xs := by
  rw [←List.takeWhile_append_dropWhile (l := xs) (p := Char.isWhitespace)]
  exact List.mem_append_right _ mem

theorem mem_strip (mem : x ∈ strip xs) : x ∈ xs := by
  unfold strip dropEnd at mem
  rw [List.mem_reverse] at mem
  have h := mem_drop mem
  rw [List.mem_reverse] at h
  exact mem_drop h

end ViveProofs.Text
