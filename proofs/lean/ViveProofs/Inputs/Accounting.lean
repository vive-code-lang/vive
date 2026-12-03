-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FormalPlan

/-! The reverse worklist counts active rules for each formal, including
    simultaneous alternatives with different prerequisites. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

abbrev Rows := Array Rule
abbrev Available := Edge → Prop
abbrev Active := Nat → Prop

def Produces (rs : Rows) (i : Nat) (k : Edge) := ∃ needs, rs[i]? = some (k,needs)
def Needs (rs : Rows) (i : Nat) (k : Edge) := ∃ key needs, rs[i]? = some (key,needs) ∧ k ∈ needs

theorem Produces.bound (r : Produces rs i k) : i < rs.size :=
  (Array.getElem?_eq_some_iff.mp r.choose_spec).1

theorem Produces.unique (a : Produces rs i k) (b : Produces rs i j) : k = j :=
  (Prod.mk.inj (Option.some.inj (a.choose_spec.symm.trans b.choose_spec))).1

theorem produces_push (rs : Rows) (r : Rule) : Produces (rs.push r) i k ↔
    (i = rs.size ∧ r.1 = k) ∨ Produces rs i k := by
  obtain ⟨key,needs⟩ := r
  rw [Produces]
  simp only [Array.getElem?_push]
  by_cases eq : i = rs.size <;> simp [Produces,eq]

theorem needs_push (rs : Rows) (r : Rule) : Needs (rs.push r) i k ↔
    (i = rs.size ∧ k ∈ r.2) ∨ Needs rs i k := by
  obtain ⟨key,needs⟩ := r
  obtain ⟨n,j⟩ := key
  rw [Needs]
  simp only [Array.getElem?_push]
  by_cases eq : i = rs.size <;> simp [Needs,eq,and_assoc]

def live (s : Frontier) (i : Nat) := s.keep[i]? = some true

def supports (rs : Rows) (on : Active) (k : Edge) := ∃ i, on i ∧ Produces rs i k

def Counted (rs : Rows) (on : Active) (count : Counts) :=
  ∀ k, ∃ ids : List Nat, ids.Nodup ∧ count.getD k 0 = ids.length ∧ ∀ i, i ∈ ids ↔ on i ∧ Produces rs i k

theorem Counted.present (h : Counted rs on count) : count.getD k 0 ≠ 0 ↔ supports rs on k := by
  obtain ⟨ids,_,size,mem⟩ := h k
  unfold supports
  rw [size]
  simp only [←mem]
  cases ids <;> simp

theorem Counted.extend (h : Counted rs (fun _ => True) count) (r : Rule) :
    Counted (rs.push r) (fun _ => True) (count.alter r.1 fun n => some (n.getD 0 + 1)) := by
  intro k
  obtain ⟨ids,unique,cases_,spec⟩ := h k
  rw [Std.HashMap.getD_alter]
  by_cases eq : r.1 = k
  · have fresh : rs.size ∉ ids := by
      intro mem
      exact Nat.lt_irrefl _ ((spec _).mp mem).2.bound
    refine ⟨rs.size::ids,List.nodup_cons.mpr ⟨fresh,unique⟩,?_,?_⟩
    · simp [eq,←Std.HashMap.getD_eq_getD_getElem?,cases_]
    · intro i
      simp only [List.mem_cons,spec,produces_push,true_and,eq,and_true]
  · exact ⟨ids,unique,by simp [eq,cases_],by simp [spec,produces_push,eq]⟩

theorem Counted.start (h : Counted rs (fun _ => True) count) :
    Counted rs (fun i => (Array.replicate rs.size true)[i]? = some true) count := by
  intro k
  obtain ⟨ids,unique,sz,read⟩ := h k
  refine ⟨ids,unique,sz,fun i => ?_⟩
  rw [read,true_and]
  exact ⟨fun m => ⟨by simp [m.bound],m⟩,And.right⟩

theorem Counted.erase (h : Counted rs on count) (del : on i) (key : Produces rs i name)
    (keep : ∀ j, on' j ↔ j ≠ i ∧ on j) :
    Counted rs on' (count.insert name (count.getD name 0 - 1)) := by
  intro k
  obtain ⟨ids,unique,size,mem⟩ := h k
  by_cases eq : name = k
  · subst k
    refine ⟨ids.erase i,unique.erase i,?_,?_⟩
    · simp [size,List.length_erase_of_mem ((mem i).mpr ⟨del,key⟩)]
    · intro j
      rw [unique.mem_erase_iff,mem,keep,and_assoc]
  · refine ⟨ids,unique,by simp [Std.HashMap.getD_insert,eq,size],?_⟩
    intro j
    rw [mem,keep]
    exact ⟨fun a => ⟨⟨fun e => eq (key.unique (e ▸ a.2)),a.1⟩,a.2⟩,fun a => ⟨a.1.2,a.2⟩⟩

end ViveProofs.Inputs
