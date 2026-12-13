-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Ends
import Vive.Core.Reference.Library.WordDeque.Scalar

/-! A left rotation cuts at the requested count. A right rotation
    cuts at the complementary count. Relate both to the standard
    list rotations and to a sequence of unit turns. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type}

namespace Rotate
open Adapter

inductive Operation where | left | right
  deriving DecidableEq
def Operation.all : List Operation := [.left,.right]
def Operation.name : Operation → String | .left => "rotate_left" | .right => "rotate_right"
def Operation.reverse : Operation → UInt64 | .left => 0 | .right => 1
def Operation.cut (n k : Nat) : Operation → Nat | .left => k | .right => n-k
def Operation.other (n k : Nat) : Operation → Nat | .left => n-k | .right => k
def Operation.list (xs : List α) (n : Nat) : Operation → List α | .left => xs.rotateLeft n | .right => xs.rotateRight n
def cut (xs : List α) (n : Nat) := xs.drop n ++ xs.take n
def order (q : Operation) (xs : List α) (k : Nat) := cut xs (q.cut xs.length k)

@[simp] theorem cut_len (xs : List α) (n) : (cut xs n).length = xs.length := by simp [cut]; omega
@[simp] theorem cut_zero (xs : List α) : cut xs 0 = xs := by simp [cut]
@[simp] theorem cut_full (xs : List α) : cut xs xs.length = xs := by simp [cut]
@[simp] theorem order_len (q : Operation) (xs : List α) (n) : (order q xs n).length = xs.length := cut_len ..
@[simp] theorem order_zero (q : Operation) (xs : List α) : order q xs 0 = xs := by cases q <;> simp [order,Operation.cut]
theorem asList (q : Operation) (xs : List α) (h : k ≤ xs.length) : order q xs k = q.list xs k := by
  by_cases e : k = 0
  · subst k; cases q <;> simp [Operation.list]
  by_cases all : k = xs.length
  · subst k
    cases q <;> simp [order,Operation.cut,Operation.list,List.rotateLeft,List.rotateRight]
  have lt : k < xs.length := by omega
  have two : ¬xs.length ≤ 1 := by omega
  cases q <;> simp [order,cut,Operation.cut,Operation.list,List.rotateLeft,List.rotateRight,two,Nat.mod_eq_of_lt lt]

theorem atIndex (xs : List α) (h : n ≤ xs.length) (i : Nat) :
    (cut xs n)[i]? = if i < xs.length-n then xs[n+i]? else if i < xs.length then xs[i-(xs.length-n)]? else none := by
  rw [cut,List.getElem?_append,List.length_drop,List.getElem?_drop,List.getElem?_take]
  by_cases first : i < xs.length-n
  · simp [first]
  · have e : i-(xs.length-n) < n ↔ i < xs.length := by omega
    simp [first,e]

private theorem left (xs : List α) (ok : k < xs.length) : cut (cut xs 1) k = cut xs (k+1) := by
  cases xs with
  | nil => simp at ok
  | cons x xs =>
    have inside : k ≤ xs.length := by simp only [List.length_cons] at ok; omega
    simp [cut,List.drop_append_of_le_length inside,List.take_append_of_le_length inside]

private theorem right (xs : List α) (ok : k < xs.length) :
    cut (cut xs (xs.length-1)) (xs.length-k) = cut xs (xs.length-(k+1)) := by
  have exists_ : xs ≠ [] := by intro e; simp [e] at ok
  obtain ⟨ys,y,rfl⟩ : ∃ ys y, xs = ys ++ [y] := ⟨xs.dropLast,xs.getLast exists_,(List.dropLast_concat_getLast exists_).symm⟩
  have inside : k ≤ ys.length := by simp only [List.length_append,List.length_singleton] at ok; omega
  let n := ys.length-k
  have h : n ≤ ys.length := Nat.sub_le ..
  have last : cut (ys++[y]) ys.length = y::ys := by simp [cut]
  simp only [List.length_append,List.length_singleton,show ys.length+1-1=ys.length by omega,last,
    show ys.length+1-k=n+1 by unfold n; omega,show ys.length+1-(k+1)=n by unfold n; omega]
  simp [cut,List.drop_append_of_le_length h,List.take_append_of_le_length h]

theorem advance (q : Operation) (xs : List α) (lt : k < xs.length) :
    order q (order q xs 1) k = order q xs (k+1) := by
  unfold order
  rw [cut_len]
  cases q
  · exact left xs lt
  · exact right xs lt

theorem split_count (q : Operation) (h : n ≤ len) : q.cut len n + q.other len n = len := by
  cases q <;> simp [Operation.cut,Operation.other] <;> omega

end Rotate

end Vive.Core.Reference.Library.WordDeque
