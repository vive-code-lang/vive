-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Flow

/-! Lift a checked path with two idempotent suspension points to arbitrary finite repetitions. The state includes the complete suspended caller and all local cells. The lemma applies to both the typed instruction and emitted label interpreters. -/
namespace Vive.C.Sync.Lock

namespace Repetition
variable {σ α : Type}
abbrev Step (σ α : Type) := σ → α → Option σ
variable (f : Step σ α) (v : Option σ)

def run (xs : List α) := v.bind (xs.foldlM f ·)

theorem append (xs ys : List α) : run f v (xs++ys) = (run f v xs).bind (ys.foldlM f ·) := by
  cases v <;> simp [run,List.foldlM_append]

def Repeat (xs : List α) (r : α) := run f v (xs++[r]) = run f v xs

variable {f v}

theorem Repeat.absorb (h : Repeat f v xs r) (n : Nat) (last : List α) :
    run f v (xs ++ List.replicate n r ++ last) = run f v (xs++last) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show xs ++ List.replicate (n+1) r ++ last = (xs++[r]) ++ (List.replicate n r ++ last) by
      simp [List.replicate_succ,List.append_assoc]]
    rw [append,h,←append,←List.append_assoc,ih]

theorem both (first : Repeat f v pre left) (second : Repeat f v (pre++mid) right) (m n : Nat) (post : List α) :
    run f v (pre ++ List.replicate m left ++ mid ++ List.replicate n right ++ post) = run f v (pre++mid++post) := by
  rw [List.append_assoc _ _ post,List.append_assoc _ mid,first.absorb,←List.append_assoc,←List.append_assoc,second.absorb]

end Repetition

end Vive.C.Sync.Lock
