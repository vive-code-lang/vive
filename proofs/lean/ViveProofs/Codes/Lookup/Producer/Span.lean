-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Positions in a concatenation of variable-sized source groups.
    These formulas apply to entries within buckets and words
    within entries. -/
namespace ViveProofs.Codes.Lookup.Producer

def start (f : α → List β) (xs : List α) (i : Nat) := ((xs.take i).flatMap f).length

theorem first {xs : List α} {i : Nat} (h : xs[i]? = some x) : xs.take (i+1) = xs.take i ++ [x] := by
  obtain ⟨live,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.take_succ_eq_append_getElem live

theorem next_start {xs : List α} (f : α → List β) (h : xs[i]? = some x) :
    start f xs (i+1) = start f xs i + (f x).length := by simp [start,first h]

theorem start_le (f : α → List β) (xs : List α) (i : Nat) : start f xs i ≤ (xs.flatMap f).length := by
  have split_ := congrArg (fun ys => (ys.flatMap f).length) (List.take_append_drop i xs)
  simp only [List.flatMap_append,List.length_append] at split_
  unfold start
  omega

theorem inside {xs : List α} (f : α → List β) (h : xs[i]? = some x) :
    start f xs i + (f x).length ≤ (xs.flatMap f).length := by rw [←next_start f h]; exact start_le ..

theorem span {xs : List α} (f : α → List β) (h : xs[i]? = some x) :
    (xs.flatMap f).drop (start f xs i) = f x ++ (xs.drop (i+1)).flatMap f := by
  have full := congrArg (List.flatMap f) (List.take_append_drop (i+1) xs)
  rw [first h,List.flatMap_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at full
  rw [←full]
  simp [start]

theorem at_member {xs : List α} (f : α → List β) (h : xs[i]? = some x) (v : (f x)[j]? = some value) :
    (xs.flatMap f)[start f xs i+j]? = some value := by
  rw [←List.getElem?_drop,span f h,List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).1]
  exact v

end ViveProofs.Codes.Lookup.Producer
