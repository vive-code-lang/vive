-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Model.Arena

namespace ViveProofs.Libraries.BTree.Store

def skip (i j : Nat) := if j < i then j else j+1

variable {i j k n : Nat}

theorem skip_lt (live : i<n) (low : j<n-1) : skip i j<n := by unfold skip;split <;> omega

theorem skip_order (low : j<k) : skip i j < skip i k := by unfold skip;split <;> split <;> omega

theorem skip_ne (i j : Nat) : skip i j ≠ i := by unfold skip;split <;> omega

theorem skip_all (low : j<n) (live : i<n) (other : j≠i) : ∃ k, k<n-1 ∧ skip i k=j := by
  by_cases lo : j<i
  · exact ⟨j,by omega,if_pos lo⟩
  exact ⟨j-1,by omega,by unfold skip;split <;> omega⟩

/-- One original sparse slot becomes vacant. Every surviving
    key, value and slot keeps its position relative to the others. -/
def erase (v : Store) (i : Nat) (live : i<v.n) : Store where
  projection := v.projection
  n := v.n-1
  cells := v.cells.set! (v.slot i) none
  slot := fun j => v.slot (skip i j)
  key := fun j => v.key (skip i j)
  value := fun j => v.value (skip i j)
  width := by simpa using v.width
  length := by simpa using Nat.le_trans (Nat.sub_le v.n 1) v.length
  unique := by
    intro j k lo hi eq
    have h := v.unique _ _ (skip_lt live lo) (skip_lt live hi) eq
    unfold skip at h
    split at h <;> split at h <;> omega
  resident := by
    intro j low
    have inside := skip_lt live low
    have ne : v.slot i ≠ v.slot (skip i j) :=
      fun eq => skip_ne i j (v.unique _ _ inside live eq.symm)
    simpa [ne] using v.resident (skip i j) inside
  complete := by
    intro slot held
    by_cases eq : v.slot i = slot
    · subst slot
      simp [v.inside live] at held
    have old : v.cells[slot]?.join.isSome := by simpa [eq] using held
    obtain ⟨j,low,read⟩ := v.complete _ old
    have ne : j≠i := fun same => eq (same ▸ read)
    obtain ⟨k,at_,hit⟩ := skip_all low live ne
    exact ⟨k,at_,by rw [hit];exact read⟩
  valid := fun _ low => v.valid _ (skip_lt live low)
  ordered := fun _ _ lt low => v.ordered _ _ (skip_order lt) (skip_lt live low)

end ViveProofs.Libraries.BTree.Store
