-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Index
import ViveProofs.Parser.Family.Scope.Position

/-! Collection and emission agree on the state inherited after
    each static table. The prepass searches in table and member
    order; the emitter visits the same rows at flattened offsets. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (selected)
open Mode (Generated LastGenerated Selects)

namespace Output

private theorem compare_ (j_in : j < n) (l_in : l < n) : Mode.Later i j k l ↔ i*n+j < k*n+l := by
  unfold Mode.Later
  rcases Nat.lt_trichotomy i k with lt | rfl | gt
  · have le := Nat.mul_le_mul_right n (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at le
    omega
  · omega
  · have le := Nat.mul_le_mul_right n (Nat.succ_le_of_lt gt)
    rw [Nat.succ_mul] at le
    omega

private theorem generated (h : SelectedRow path b v j row) : Generated path b v j m ↔ Selects row.text m := by
  have ok := (selected_row ..).mpr h
  unfold Generated
  dsimp only at ok
  simp [ok]

private theorem position (h : Selection file b rows) (hi : i < b.family.rows.size) (hj : j < b.body.rows.size) :
    ∃ x, rows[i*b.body.rows.size+j]? = some x ∧ SelectedRow file b b.family.rows[i] j x := by
  apply Copies.at h (i:=i) _ hj
  simp [hi]

theorem Selection.final (h : Selection file b rows) :
    Scope.Last (fun row : ExpandedRow => Selects row.text) rows m ↔ LastGenerated file b m := by
  rw [Scope.last_iff]
  constructor
  · rintro ⟨_,found,idx,yes,tail⟩
    obtain ⟨i,j,v,where_,hj,rfl,hit,_⟩ := h.origin idx
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp where_
    refine ⟨i,j,hi,hj,(generated hit).mpr yes,?_⟩
    intro k l hk hl later val switch_
    obtain ⟨z,at_,item⟩ := position h hk hl
    exact tail _ z ((compare_ hj hl).mp later) at_ val ((generated item).mp switch_)
  · rintro ⟨i,j,hi,hj,won,tail⟩
    obtain ⟨r,at_,member⟩ := position h hi hj
    refine ⟨_,r,at_,(generated member).mp won,?_⟩
    intro where_ z later idx val change
    obtain ⟨k,l,v,place,hl,rfl,item,_⟩ := h.origin idx
    obtain ⟨hk,rfl⟩ := Array.getElem?_eq_some_iff.mp place
    exact tail k l hk hl ((compare_ hj hl).mpr later) val ((generated item).mpr change)

theorem following (source : Block file lines first b) (read : selected file b s = .ok t) :
    t.arithmetic = b.arithmetic?.getD s.arithmetic := by
  obtain ⟨_,rows,flow⟩ := selected_iff.mp read
  have charge := Scope.search_iff.mp flow.2
  have eq (m) : b.arithmetic? = some m ↔ Scope.Last (fun row : ExpandedRow => Selects row.text) _ m :=
    (Mode.actual_iff source).trans rows.final.symm
  exact ((Mode.change_iff eq).mpr charge).symm

end Output

end ViveProofs.Parser.Family
