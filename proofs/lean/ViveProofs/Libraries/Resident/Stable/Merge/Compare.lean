-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Merge.Write

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Merge

variable {p : Checked} {q : CheckedProc} {w : Window} {src dst : Indices}
  {lo mid hi i j k : Nat} {pol : RunPolicy} {m : Memory}
  (g : Layout p q) (h : Valid w src lo mid hi) (fits : hi ≤ dst.size)
  (here : Gathering w src dst lo mid hi i j k) (more : More w src p pol q m lo mid hi (k+1))

def loaded (w : Window) (src dst : Indices) (lo mid hi i j k : Nat) (s : Bank) :=
  ((state w src dst lo mid hi i j k s).set 11 (reg (src.map i))).set 12 (reg (src.map j))

include g h fits here more in
private theorem choose (a : i < mid) (b : j < hi) (rank : Rank w.order (w.read w.initial (src.map i))
    (w.read w.initial (src.map j)) r) (s : Bank) :
    PC p pol q 11 m ((loaded w src dst lo mid hi i j k s).put 7 r) (result w src dst lo mid hi m) := by
  refine At.eq (g.body.site 11) r rfl ?_ ?_
  · intro reverse_
    refine At.drop (g.body.site 14) r rfl rfl (At.jump (g.body.site 15) ?_)
    have le : (ordering w).le (src.map j) (src.map i) :=
      ⟨rank.right.mp (by rw [reverse_]; decide),fun h => ((rank.left.mpr h) reverse_).elim⟩
    exact At.rebase (right g h fits here more b (fun _ => le)) rfl
  · intro forward
    refine At.drop (g.body.site 12) r rfl rfl (At.jump (g.body.site 13) ?_)
    have le := h.pair.tie_left ⟨here.i_low,a⟩ ⟨here.j_low,b⟩ (rank.left.mp forward)
    exact At.rebase (left g h fits here more a (fun _ => le)) rfl

include g h fits here more in
theorem both (cmp : Compares Window.sharedArgs p g.cmp.proc w)
    (a : i < mid) (b : j < hi) (s : Bank) :
    PC p pol q 8 m (state w src dst lo mid hi i j k s) (result w src dst lo mid hi m) := by
  have below :=  Nat.lt_of_lt_of_le a h.pair.hi
  have u := (h.pair.from_ ⟨here.i_low,below⟩).2
  have v := (h.pair.right.from_ _ ⟨here.j_low,b⟩).2
  obtain ⟨fuel,r,ran,post⟩ := cmp pol m w.initial h.valid _ _ (Nat.lt_of_lt_of_le u h.below) (Nat.lt_of_lt_of_le v h.below)
  refine Indices.load (g.body.site 8) src rfl rfl (Nat.lt_of_lt_of_le below h.input) (Nat.lt_trans below h.sized) ?_
  refine Indices.load (g.body.site 9) src rfl rfl (Nat.lt_of_lt_of_le b h.input) (Nat.lt_trans b h.sized) ?_
  refine At.call g.cmp (g.body.site 10) (·.set 7 (r.map Value.word)) ran rfl (by exact Nat.le_refl 5)
    (restore_set (by simp) rfl) ?_
  cases r with
  | some x => exact choose g h fits here more a b post s
  | none =>
    exact At.finish (g.body.site 28) (args w src dst lo mid hi) rfl ⟨dst,rfl,rfl,.refl,by simp,fun _ => post⟩

end Merge

end ViveProofs.Libraries.Resident.Stable
