-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallFrame.Model
import Vive.Analysis.Reachable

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
  constructor
  · intro yes
    obtain ⟨⟨u,v⟩,mem,hit⟩ := List.mem_filterMap.mp yes
    have eq : c = v ∧ u = p := by simpa using hit
    rwa [eq.2,←eq.1] at mem
  exact fun m => List.mem_filterMap.mpr ⟨(p,c),m,by simp⟩

private def index (back : Parents) (edge : Edge) :=
  back.alter edge.2 (fun old=>some (edge.1::old.getD []))

private theorem flat (ps : List Formal) (back : Parents) (lookup : Bodies) :
    ps.foldl (fun b p=>(children lookup p).foldl (fun b c=>index b (p,c)) b) back =
      (links lookup ps).foldl index back := by
  induction ps generalizing back with
  | nil => rfl
  | cons p ps ih =>
    simp only [links,List.flatMap_cons,List.foldl_append,List.foldl_cons,List.foldl_map]
    exact ih _

theorem indexed (lookup : Bodies) (work : List Formal) :
    parents lookup work = (links lookup work).foldl index {} := by
  rw [←flat]
  rfl

private theorem column (rows : List Edge) (back : Parents) (c : Formal) :
    (rows.foldl index back).getD c [] = (incoming rows c).reverse ++ back.getD c [] := by
  induction rows generalizing back with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨p,t⟩ := e
    rw [List.foldl_cons,ih,index,Std.HashMap.getD_alter]
    by_cases same : t = c
    · simp [incoming,same,Std.HashMap.getD_eq_getD_getElem?]
    · simp [incoming,same,Ne.symm same]

theorem parents_eq (lookup : Bodies) (work : List Formal) (child : Formal) :
    (parents lookup work).getD child [] = (incoming (links lookup work) child).reverse := by
  simp [indexed,column]

theorem parent_iff : p ∈ (parents lookup work).getD c [] ↔ p ∈ work ∧ c ∈ children lookup p := by
  simp only [parents_eq,List.mem_reverse,incoming_iff,link_iff]

end Scheduling
end Vive.Core.CallFrame
