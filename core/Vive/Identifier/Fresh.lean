-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Lemmas

namespace Vive.Identifier

private noncomputable def longest : List String → Nat
  | [] => 0
  | name :: names => max name.length (longest names)

private theorem member_length (member : value ∈ names) : value.length ≤ longest names := by
  induction names with
  | nil => simp at member
  | cons name names ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst value
      exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

/-- Append the chosen marker until the symbol is unused. The
    maximum length of the finite occupied set occurs only in the termination proof. -/
def fresh (used : Std.HashMap String α) (mark : Char) (name : String) : String :=
  if _occupied : used.contains name then fresh used mark (name.push mark) else name
termination_by longest used.keys + 1 - name.length
decreasing_by
  have bound := member_length (Std.HashMap.mem_keys.mpr (Std.HashMap.mem_iff_contains.mpr _occupied))
  rw [String.length_push]
  omega

theorem fresh_unused (used : Std.HashMap String α) (mark : Char) (name : String) :
    fresh used mark name ∉ used := by
  fun_induction fresh used mark name with
  | case1 current occupied ih =>
    rw [fresh,dif_pos occupied]
    exact ih
  | case2 current free =>
    rw [fresh,dif_neg free]
    exact fun present => free (Std.HashMap.mem_iff_contains.mp present)

theorem fresh_extends (used : Std.HashMap String α) (mark : Char) (name : String) :
    ∃ tail, fresh used mark name = name ++ tail := by
  fun_induction fresh used mark name with
  | case1 current occupied ih =>
    obtain ⟨tail,shape⟩ := ih
    refine ⟨String.singleton mark ++ tail,?_⟩
    rw [fresh,dif_pos occupied,shape,←String.append_assoc]
    rfl
  | case2 current free =>
    rw [fresh,dif_neg free]
    exact ⟨"",by simp⟩

end Vive.Identifier
