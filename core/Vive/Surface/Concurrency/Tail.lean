-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Scope
import Vive.Core.Result

namespace Vive.Surface.Concurrency

/-- The continuation is a suffix of the source body after the launch prefix. -/
theorem scope_tail (ok : scope path group body = .ok spec) : ∃ i, spec.tail = body.extract i body.size := by
  unfold scope at ok
  obtain ⟨_, _, ok⟩ := Core.Result.bind_ok ok
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨_, _, ok⟩ := Core.Result.bind_ok ok
  split at ok <;> (try split at ok)
  all_goals obtain ⟨_, _, ok⟩ := Core.Result.bind_ok ok
  all_goals obtain ⟨_, _, ok⟩ := Core.Result.bind_ok ok
  all_goals cases Except.ok.inj ok; exact ⟨_, rfl⟩

private theorem drop_size [SizeOf α] (xs : List α) (n : Nat) : sizeOf (xs.drop n) ≤ sizeOf xs := by
  induction xs generalizing n with
  | nil => simp
  | cons x rest ih =>
    cases n with
    | zero => simp
    | succ n => have bound := ih n; simp; omega

theorem scope_tail_size (ok : scope path group body = .ok spec) : sizeOf spec.tail ≤ sizeOf body := by
  obtain ⟨i, hi⟩ := scope_tail ok
  have lift (xs : Array Stmt) : sizeOf xs = 1 + sizeOf xs.toList := by cases xs; simp
  rw [hi, lift, lift]
  rw [Array.toList_extract, List.extract, ← Array.length_toList, ← List.length_drop, List.take_length]
  exact Nat.add_le_add_left (drop_size body.toList i) 1

/-- Carry the suffix bound into recursive consumers of the scope. -/
@[inline] def readScope (path : String) (group : Token) (body : Array Stmt) :
    Except String {s : Scope // sizeOf s.tail ≤ sizeOf body} :=
  match h : scope path group body with
  | .ok spec => .ok ⟨spec, scope_tail_size h⟩
  | .error message => .error message

end Vive.Surface.Concurrency
