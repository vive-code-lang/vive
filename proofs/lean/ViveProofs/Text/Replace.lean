-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Replace.Reader

/-! Relate the actual UTF-8 replacement loop to substitution of a
    single scalar throughout a list of Unicode characters. -/
namespace ViveProofs.Text

def substitute (c : Char) (replacement : List Char) (xs : List Char) :=
  xs.flatMap fun x => if x = c then replacement else [x]

@[simp] theorem substitute_nil : substitute c ys [] = [] := rfl

@[simp] theorem substitute_cons (x : Char) :
    substitute c ys (x::xs) = (if x=c then ys else [x]) ++ substitute c ys xs := by
  simp [substitute]

theorem substitute_absent (absent : c ∉ xs) : substitute c ys xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons,not_or] at absent
    simp [Ne.symm absent.1,ih absent.2]

private theorem singleton (c : Char) (rep xs : List Char) : Replaces [c] rep xs (substitute c rep xs) := by
  induction xs with
  | nil => exact .stop
  | cons x xs ih =>
    by_cases same : x = c
    · subst x
      rw [substitute_cons,if_pos rfl]
      exact .hit (by simp) ih
    · rw [substitute_cons,if_neg same]
      exact .skip (fun _ e => same (List.cons.inj e).1) ih

theorem replace_scalar (s rep : String) (c : Char) :
    (s.replace (String.singleton c) rep).data = substitute c rep.data s.data :=
  (replacement s (String.singleton c) rep (by simp)).same (singleton c rep.data s.data) rfl

end ViveProofs.Text
