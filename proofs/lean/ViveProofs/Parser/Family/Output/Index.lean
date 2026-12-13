-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Table
import ViveProofs.Parser.Family.Output.Named

/-! Locate every selected body row by its exact output offset.
    A named instance has at most one preceding mode marker. -/
namespace ViveProofs.Parser.Family

namespace Output

theorem Named.member (h : Named u line mode rows) (live : j < u.family.body.size) :
    ∃ r, rows[(marks line mode u.family.arithmetic).length+j]? = some r ∧ NamedRow u "" (some line) j r := by
  obtain ⟨body,m,copy,_,rfl⟩ := h
  obtain ⟨r,read,row⟩ := Each.at copy live
  refine ⟨r,?_,by simpa using row⟩
  unfold enclosed
  have size := Each.length copy
  rw [List.getElem?_append_left (by simp [size]; omega),List.getElem?_append_right (by omega)]
  simpa only [Nat.add_sub_cancel_left] using read

theorem Copies.at (h : Copies file b vs rows) (input : vs[i]? = some v) (live : j < b.body.rows.size) :
    ∃ r, rows[i*b.body.rows.size+j]? = some r ∧ SelectedRow file b v j r := by
  induction h generalizing i with
  | empty => cases input
  | next first _ ih =>
    have size := Each.length first
    cases i with
    | zero =>
      cases input
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by omega)]
      simpa using Each.at first live
    | succ i =>
      rw [Nat.succ_mul,List.getElem?_append_right (by omega)]
      rw [size,show i*b.body.rows.size+b.body.rows.size+j-b.body.rows.size = i*b.body.rows.size+j by omega]
      exact ih input

theorem Copies.position (h : Copies file b vs rows) (at_ : rows[k]? = some out) :
    ∃ i j v, vs[i]? = some v ∧ j < b.body.rows.size ∧ k = i*b.body.rows.size+j ∧ SelectedRow file b v j out := by
  induction h generalizing k with
  | empty => cases at_
  | next first _ ih =>
    have size := Each.length first
    by_cases within : k < b.body.rows.size
    · rw [List.getElem?_append_left (by omega)] at at_
      obtain ⟨_,read⟩ := Each.member first at_
      exact ⟨0,k,_,rfl,within,by simp,by simpa using read⟩
    · rw [List.getElem?_append_right (by omega)] at at_
      obtain ⟨i,j,v,hit,pos,eq,item⟩ := ih at_
      exact ⟨i+1,j,v,hit,pos,by rw [Nat.succ_mul]; omega,item⟩

theorem Selection.origin (h : Selection file b rows) (read : rows[k]? = some out) :
    ∃ i j values, b.family.rows[i]? = some values ∧ j < b.body.rows.size ∧ k = i*b.body.rows.size+j ∧
      SelectedRow file b values j out ∧ out.origin.number = b.body.first + j + 1 := by
  obtain ⟨i,j,v,one,live,pos,member⟩ := Copies.position h read
  exact ⟨i,j,v,by simpa using one,live,pos,member,member.origin.2⟩

end Output

end ViveProofs.Parser.Family
