-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Analysis.Reachable
import Vive.Analysis.Tables

/-! The reverse index of the preservation solver records each forwarding occurrence, in reverse discovery order. -/
namespace Vive.Core.CallFrame
open Analysis.Reachable

/-- Reconstruct the callers of each formal in reverse discovery order. -/
def parents (lookup : Bodies) (work : List Formal) : Parents :=
  work.foldl (fun back key => addParents back key (children lookup key)) {}

private theorem recorded (lookup : Bodies) (work prior : List Formal) (back : Parents) :
    (work.map (discoveryIndex.row lookup)).foldl discoveryIndex.record (prior,back) =
      (work.reverse ++ prior,work.foldl (fun b k => addParents b k (children lookup k)) back) := by
  induction work generalizing prior back with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.map_cons,List.foldl_cons,discoveryIndex.record,discoveryIndex.row]
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Discovery and reverse indexing agree with separate ordered traversals,
    including every occurrence of a repeated operand. -/
theorem discoveryIndex_eq (lookup : Bodies) (needs : List Formal) :
    discoveryIndex lookup needs =
      let work := (discovery lookup needs).toOption.getD []
      (work,parents lookup work) := by
  unfold discoveryIndex
  cases ran : foldFromRoots needs (discoveryIndex.row lookup) (fun r => .ok r.2) discoveryIndex.record ([],{}) with
  | ok out =>
    obtain ⟨work,seen,_,result⟩ := foldFromRoots_order ran
    change discovery lookup needs = .ok work at seen
    simp [seen,result,recorded,parents,Except.toOption]
  | error _ =>
    cases seen : discovery lookup needs
    · rfl
    obtain ⟨_,ok,_⟩ := foldFromRoots_of_order (inspect:=discoveryIndex.row lookup)
      (getCalls:=fun r => .ok r.2) (add:=discoveryIndex.record) (start:=([],{})) seen
    rw [ran] at ok
    contradiction

namespace Scheduling

abbrev Edge := Formal × Formal

/-- Multiple calls forwarding the same slot produce separate index entries. -/
def links (lookup : Bodies) (work : List Formal) : List Edge :=
  work.flatMap fun p => (children lookup p).map (p,·)

theorem link_iff : (p,c) ∈ links lookup work ↔ p ∈ work ∧ c ∈ children lookup p := by simp [links]

def incoming (es : List Edge) (dst : Formal) : List Formal :=
  es.filterMap fun (src,c) => if dst == c then some src else none

theorem incoming_iff : p ∈ incoming links_ c ↔ (p,c) ∈ links_ := by
  cases p; cases c; simp [incoming,List.mem_filterMap,Prod.exists,and_comm,and_left_comm,and_assoc]

/-- The first edge to a child occupies the last position in its column. -/
theorem indexed (lookup : Bodies) (work : List Formal) :
    parents lookup work = Analysis.groupRows (links lookup work).reverse Prod.swap := by
  simp only [parents,links,Analysis.groupRows,List.foldr_reverse,List.flatMap_def,List.foldl_flatten,List.foldl_map]
  rfl

theorem parents_eq (lookup : Bodies) (work : List Formal) (child : Formal) :
    (parents lookup work).getD child [] = (incoming (links lookup work) child).reverse := by
  rw [indexed,Std.HashMap.getD_eq_getD_getElem?,Analysis.groupRows_eq,List.filterMap_map,List.filterMap_reverse]
  simp only [incoming,Function.comp_def,Prod.swap,beq_iff_eq,eq_comm (a := child)]

theorem parent_iff : p ∈ (parents lookup work).getD c [] ↔ p ∈ work ∧ c ∈ children lookup p := by
  simp only [parents_eq,List.mem_reverse,incoming_iff,link_iff]

end Scheduling
end Vive.Core.CallFrame
