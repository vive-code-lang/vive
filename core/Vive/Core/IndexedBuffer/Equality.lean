-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations

namespace Vive.Core.IndexedBuffer

private theorem equalElements_eq (x y : Array α) (eqv : α → α → Bool)
    (eqAt : (i : Nat) → i < n → i < m → Bool) (hx : x.size = n) (hy : y.size = m)
    (same : ∀ i hi hj, eqAt i hi hj = eqv (x[i]'(hx.symm ▸ hi)) (y[i]'(hy.symm ▸ hj))) :
    equalElements n m eqAt = x.isEqv y eqv := by
  subst n; subst m
  unfold equalElements Array.isEqv
  split
  · rename_i h
    have loop (k : Nat) (hk : k ≤ x.size) :
        equalElements.go x.size y.size eqAt h k hk = Array.isEqvAux x y h eqv k hk := by
      induction k with
      | zero => rfl
      | succ k ih => rw [equalElements.go,Array.isEqvAux,same,ih]
    exact loop _ _
  · rfl

theorem equalSlices_eq (x y : Subarray α) (eqv : α → α → Bool) :
    equalSlices x y eqv = (materialize x).isEqv (materialize y) eqv := by
  have size (s : Subarray α) : (materialize s).size = s.size := by
    simp [materialize, Subarray.size, Nat.min_eq_left s.stop_le_array_size]
  apply equalElements_eq _ _ _ _ (size x) (size y)
  intro i hi hj
  simp only [materialize, Array.getElem_extract]
  rfl

theorem equalBytes_eq (x y : ByteArray) : equalBytes x y = (x.data == y.data) :=
  equalElements_eq x.data y.data _ _ rfl rfl fun _ _ _ => rfl

end Vive.Core.IndexedBuffer
