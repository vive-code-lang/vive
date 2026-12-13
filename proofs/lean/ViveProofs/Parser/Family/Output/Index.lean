-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Table
import ViveProofs.Parser.Family.Output.Named

/-! Locate every selected body row by its exact output offset.
    A named instance has one preceding group boundary. -/
namespace ViveProofs.Parser.Family

namespace Output

theorem Named.member (h : Named u line rows) (live : j < u.family.body.size) :
    ∃ r, rows[j+1]? = some r ∧ NamedRow u "" (some line) j r := by
  obtain ⟨body,copy,rfl⟩ := h
  obtain ⟨r,read,row⟩ := Each.at copy live
  refine ⟨r,?_,by simpa using row⟩
  unfold enclosed
  have size := Each.length copy
  rw [List.getElem?_append_left (by simp [size]; omega)]
  exact read

open Vive.Surface.Frame (StaticBlock ExpandedRow)
open Vive.Surface.Frame.FamilyOutput (enter dedent)

def Boundary (b : StaticBlock) (r : ExpandedRow) :=
  r = enter (b.body.first+1) ∨ r = dedent (b.body.first+1)

private theorem ScopedItem.at (h : ScopedItem file b v rows) (live : j < b.body.rows.size) :
    ∃ r, rows[1+j]? = some r ∧ SelectedRow file b v j r := by
  obtain ⟨_,item,rfl⟩ := h
  obtain ⟨r,hit,read⟩ := Each.at item live
  refine ⟨r,?_,by simpa using read⟩
  rw [scopedRows,List.getElem?_append_left (by simp [Each.length item]; omega),Nat.add_comm 1 j]
  exact hit

private theorem ScopedItem.index (h : ScopedItem file b v rows) (hit : rows[k]? = some r) :
    Boundary b r ∨ ∃ j, j < b.body.rows.size ∧ k = 1+j ∧ SelectedRow file b v j r := by
  obtain ⟨body,item,rfl⟩ := h
  have size := Each.length item
  unfold scopedRows at hit
  cases k with
  | zero => exact .inl (.inl (Option.some.inj hit).symm)
  | succ j =>
    by_cases live : j < b.body.rows.size
    · rw [List.getElem?_append_left (by simp [size]; omega)] at hit
      change body[j]? = some r at hit
      exact .inr ⟨j,live,by omega,by simpa using (Each.member item hit).2⟩
    · rw [List.getElem?_append_right (by simp [size]; omega)] at hit
      exact .inl (.inr (List.mem_singleton.mp (List.mem_of_getElem? hit)))

theorem Copies.at (h : Copies file b vs rows) (input : vs[i]? = some v) (live : j < b.body.rows.size) :
    ∃ r, rows[i*width b+1+j]? = some r ∧ SelectedRow file b v j r := by
  induction h generalizing i with
  | empty => cases input
  | next first _ ih =>
    have size := first.length
    cases i with
    | zero =>
      cases input
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by unfold width at size; omega)]
      exact first.at live
    | succ i =>
      rw [Nat.succ_mul,List.getElem?_append_right (by omega)]
      rw [size,show i*width b+width b+1+j-width b = i*width b+1+j by omega]
      exact ih input

theorem Copies.position (h : Copies file b vs rows) (at_ : rows[k]? = some out) :
    Boundary b out ∨ ∃ i j v, vs[i]? = some v ∧ j < b.body.rows.size ∧
      k = i*width b+1+j ∧ SelectedRow file b v j out := by
  induction h generalizing k with
  | empty => cases at_
  | next first _ ih =>
    have size := first.length
    by_cases within : k < width b
    · rw [List.getElem?_append_left (by omega)] at at_
      rcases first.index at_ with control | ⟨j,live,eq,read⟩
      · exact .inl control
      · exact .inr ⟨0,j,_,rfl,live,by simpa using eq,read⟩
    · rw [List.getElem?_append_right (by omega)] at at_
      rcases ih at_ with control | ⟨i,j,v,hit,pos,eq,item⟩
      · exact .inl control
      · exact .inr ⟨i+1,j,v,hit,pos,by rw [Nat.succ_mul]; omega,item⟩

theorem Selection.origin (h : Selection file b rows) (read : rows[k]? = some out) :
    Boundary b out ∨ ∃ i j values, b.family.rows[i]? = some values ∧ j < b.body.rows.size ∧
      k = i*width b+1+j ∧ SelectedRow file b values j out ∧ out.origin.number = b.body.first + j + 1 := by
  rcases Copies.position h read with control | ⟨i,j,v,one,live,pos,member⟩
  · exact .inl control
  · exact .inr ⟨i,j,v,by simpa using one,live,pos,member,member.origin.2⟩

end Output

end ViveProofs.Parser.Family
