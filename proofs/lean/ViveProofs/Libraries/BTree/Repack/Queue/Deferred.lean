-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Resume
import ViveProofs.Libraries.BTree.Repack.Queue.Worker

namespace ViveProofs.Libraries.BTree.Repack

open Resident.Stable (Indices)

theorem Space.move (sp : Space w a top n) (same : z.size = w.size) : Space z a top n :=
  ⟨sp.base,sp.node,same.symm ▸ sp.rest,same.symm ▸ sp.fit,sp.addr,sp.aligned⟩

theorem Deferred.move (d : Deferred w sep c n h after) (same : z.size = w.size)
    (kept : ∀ j, j = sep+9 ∨ c ≤ j ∧ j < c+3 → z.map j = w.map j) : Deferred z sep c n h after :=
  ⟨d.first,d.later,same.symm ▸ d.end_,(kept _ (.inl rfl)).trans d.edge,
    (kept _ (by omega)).trans d.count,(kept _ (by omega)).trans d.unit,(kept _ (by omega)).trans d.parent⟩

namespace Queue

variable (t : Size a (h+1) n)

theorem outside (w : Indices) (edge : a+10+i ≠ j) (child : ¬(address top i ≤ j ∧ j < address top i+3)) :
    (reserve t w top next i).map j = w.map j := by
  unfold reserve wire
  rw [Indices.kept _ (show address top i+2 ≠ j by omega),
      Indices.kept _ (show address top i+1 ≠ j by omega),
      Indices.kept _ (show address top i ≠ j by omega),w.kept edge]

theorem deferred (sp : Space w a top n) (live : i < t.keys)
    (digit : 10^(h+1) < UInt64.size) (saved : next < UInt64.size) :
    Deferred (reserve t w top next i) (a+1+i) (address top i) (t.len i) h (prior a next i) := by
  let c := address top i
  let b := wire w a top i
  let z := b.write c (t.len i)
  let x := z.write (c+1) (10^h)
  let dst := x.write (c+2) (prior a next i)
  have same : b.size = w.size ∧ z.size = w.size ∧ x.size = w.size ∧ dst.size = w.size := by simp [b,z,x,dst]
  have fit := sp.fit
  have small : i < 9 := by have := t.digits; unfold Size.keys at live; omega
  have low : a+10+i < c := by have := sp.node; unfold c address; omega
  have high : c+20 ≤ w.size := (fits t sp (Nat.le_of_lt live)).1
  have count := t.upper i
  have unit : 10^h ≤ 10^(h+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have after : prior a next i < UInt64.size := by unfold prior; split <;> omega
  change Deferred dst (a+1+i) c _ _ _
  refine ⟨by omega,by omega,by omega,?_,?_,?_,?_⟩
  · rw [show a+1+i+9 = a+10+i by omega]
    unfold dst x z b wire
    rw [Indices.kept _ (show c+2 ≠ a+10+i by omega),Indices.kept _ (show c+1 ≠ a+10+i by omega),
      Indices.kept _ (show c ≠ a+10+i by omega)]
    exact w.at_write (by omega) (show c < UInt64.size by omega)
  · unfold dst x z
    rw [Indices.kept _ (show c+2 ≠ c by omega),Indices.kept _ (show c+1 ≠ c by omega)]
    exact b.at_write (by omega) (by omega)
  · unfold dst x
    rw [Indices.kept _ (show c+2 ≠ c+1 by omega)]
    exact z.at_write (by omega) (by omega)
  · exact x.at_write (by omega) after

end Queue

end ViveProofs.Libraries.BTree.Repack
