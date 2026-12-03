-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Output

/-! A contiguous range of rows rendered in ascending template
    order. Its source index is the starting position plus the
    output ordinal. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)

namespace Output

inductive Each (render : Nat → ExpandedRow → Prop) : Nat → Nat → List ExpandedRow → Prop
  | empty : Each render i 0 []
  | next (row : render i x) (tail : Each render (i+1) n xs) : Each render i (n+1) (x::xs)

theorem Each.length (h : Each f i n rows) : rows.length = n := by induction h <;> simp_all

theorem Each.member (h : Each f i n rows) (get : rows[j]? = some r) : j < n ∧ f (i+j) r := by
  induction h generalizing j with
  | empty => cases get
  | next row _ ih =>
    cases j with
    | zero => cases get; exact ⟨by omega,row⟩
    | succ j =>
      obtain ⟨lt,hit⟩ := ih get
      exact ⟨by omega,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hit⟩

theorem Each.at (h : Each f i n rows) (live : j < n) : ∃ r, rows[j]? = some r ∧ f (i+j) r := by
  have size : j < rows.length := h.length.symm ▸ live
  exact ⟨rows[j],List.getElem?_eq_getElem size,(h.member (List.getElem?_eq_getElem size)).2⟩

theorem Each.unique (h : Each f i n xs) (k : Each f i n ys) (one : ∀ i a b, f i a → f i b → a = b) : xs = ys := by
  induction h generalizing ys with
  | empty => cases k; rfl
  | next x _ ih =>
    cases k with
    | next y rest => rw [one _ _ _ x y,ih rest]

theorem Each.snoc (h : Each f i n rows) (last : f (i+n) x) : Each f i (n+1) (rows++[x]) := by
  induction h with
  | empty => exact .next last .empty
  | next row rest ih =>
    exact .next row (ih (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using last))

theorem Each.last (h : Each f i (n+1) rows) : ∃ pre x, rows = pre ++ [x] ∧ Each f i n pre ∧ f (i+n) x := by
  induction n generalizing i rows with
  | zero =>
    cases h with
    | next row tail => cases tail; exact ⟨[],_,rfl,.empty,row⟩
  | succ n ih =>
    cases h with
    | next row tail =>
      obtain ⟨pre,x,rfl,each,final⟩ := ih tail
      exact ⟨_::pre,x,rfl,.next row each,by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using final⟩

end Output

end ViveProofs.Parser.Family
