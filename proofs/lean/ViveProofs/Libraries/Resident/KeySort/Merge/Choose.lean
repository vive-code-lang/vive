-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Merge.Write

namespace ViveProofs.Libraries.Resident.KeySort

open Vive.Core Reference Library IndexedSort

namespace Merge

open Stable (Indices Pair Progress Run)

variable {p : Checked} {q : CheckedProc} {v : Rows} {src dst : Indices}
  {lo mid hi i j k : Nat} {pol : RunPolicy} {m : Memory}
  (g : Layout p q v.plan) (h : Valid v src lo mid hi) (fits : hi ≤ dst.size)
  (here : Gathering v src dst lo mid hi i j k) (more : More v src p pol q m lo mid hi (k+1))

include g h fits here more

private theorem choose (a : i < mid) (b : j < hi) (rank : Rank v.order (v.values (src.map i)) (v.values (src.map j)) r)
    (s : Bank) : PC p pol q 9 m ((((state v src dst lo mid hi i j k s).set 10 (reg (src.map i))).set 11
      (reg (src.map j))).put 9 r) (result v src dst lo mid hi m) := by
  refine At.branch (g.body.site 9) (r ≠ 2) ?_ ?_ ?_
  · rcases rank.values with e | e | e <;> rw [e] <;> rfl
  · intro le
    have cmp := h.pair.tie_left ⟨here.i_low,a⟩ ⟨here.j_low,b⟩ (rank.left.mp le)
    exact At.rebase (left g h fits here more a (fun _ => cmp)) rfl
  · intro no
    have eq : r = 2 := Classical.byContradiction no
    have cmp : v.positions.le (src.map j) (src.map i) :=
      ⟨rank.right.mp (by rw [eq]; decide),fun h => ((rank.left.mpr h) eq).elim⟩
    exact At.rebase (right g h fits here more b (fun _ => cmp)) rfl

theorem both (a : i < mid) (b : j < hi) (s : Bank) :
    PC p pol q 6 m (state v src dst lo mid hi i j k s) (result v src dst lo mid hi m) := by
  have low := Nat.lt_of_lt_of_le a h.pair.hi
  have x := (h.pair.from_ ⟨here.i_low,low⟩).2
  have y := (h.pair.right.from_ _ ⟨here.j_low,b⟩).2
  obtain ⟨_,r,ran,rank⟩ := Compare.worker (pol := pol) (m := m) (v := v) g.compare
    (Nat.lt_of_lt_of_le x h.below) (Nat.lt_of_lt_of_le y h.below) (s 9)
  refine Indices.load (g.body.site 6) src rfl rfl (Nat.lt_of_lt_of_le low h.input) (Nat.lt_trans low h.sized) ?_
  refine Indices.load (g.body.site 7) src rfl rfl (Nat.lt_of_lt_of_le b h.input) (Nat.lt_trans b h.sized) ?_
  refine At.call g.cmp (g.body.site 8) (·.put 9 r) ran rfl (by exact Nat.le_refl 4)
    (restore_set (by simp) rfl) ?_
  exact choose g h fits here more a b rank s

end Merge

end ViveProofs.Libraries.Resident.KeySort
