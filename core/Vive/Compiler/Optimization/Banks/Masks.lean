-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Banks.StackFlow
import Vive.Compiler.Optimization.Banks.Rows

/-! Relate the may-save mask to the actual stacks. A pop removes
one saved word on success and establishes emptiness on refusal. -/
namespace Vive.Compiler.Optimization.Banks
open Core Reference
variable {rows : List Identity} {full : Mask} {k : Nat}

def Empty (ks : List Identity) (marked : Mask) := ∀ (i : Nat) (row : Identity), i ∉ marked → ks[i]? = some row → row.saved = []

theorem Empty.widen (h : Empty rows full) (inc : Covers total full) : Empty rows total :=
  fun i row absent hit => h i row (fun m => absent (inc _ m)) hit

theorem Empty.push (h : Empty rows full) : Empty (rows.modify k (Banks.push v)) (k :: full) := by
  intro i row absent hit
  have apart : k ≠ i := fun eq => absent (by simp [eq])
  rw [List.getElem?_modify_ne _ _ apart] at hit
  exact h _ _ (fun e => absent (.tail _ e)) hit

theorem Empty.pop (h : Empty rows full) : Empty (rows.modify k Banks.pop) full := by
  intro i row absent hit
  by_cases at_ : k = i
  · subst i
    rw [List.getElem?_modify_eq] at hit
    obtain ⟨old,got,rfl⟩ := Option.map_eq_some.mp hit
    simp [Banks.pop,h _ _ absent got]
  · rw [List.getElem?_modify_ne _ _ at_] at hit
    exact h _ _ absent hit

theorem Empty.failed (h : Empty rows full) (known : rows[k]? = some r) (miss : r.saved = []) :
    Empty rows (if dst = (yes : Nat) then full else full.filter (· != k)) := by
  split
  · exact h
  · intro i row absent hit
    by_cases at_ : i = k
    · subst i; cases known.symm.trans hit; exact miss
    · apply h _ _ _ hit
      simpa [at_] using absent

end Vive.Compiler.Optimization.Banks
