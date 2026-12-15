-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.FormalPlan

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

def names (name : String) (rules : Rules) := rules.map fun (i,deps) => ((name,i),deps)
def flatten (s : Summaries) := s.flatMap fun (name,rules) => names name rules

def Back (rs : Rows) (table : Incidence) := ∀ k i, i ∈ table.getD k [] ↔ Needs rs i k

structure Built (g : Network) (rs : Rows) : Prop where
  keys : g.keys = rs.map Prod.fst
  back : Back rs g.dependents
  forward : ∀ k i, i ∈ g.produces.getD k [] ↔ Produces rs i k

private theorem empty (n : Nat) : Built { produces := .emptyWithCapacity n, dependents := .emptyWithCapacity n } #[] :=
  ⟨rfl,by simp [Back,Needs],by simp [Produces]⟩

private theorem marked (id : Nat) (d : Incidence) (needs : List Edge) :
    i ∈ (needs.foldl (mark id) d).getD k [] ↔ (i = id ∧ k ∈ needs) ∨ i ∈ d.getD k [] := by
  induction needs generalizing d with
  | nil => simp
  | cons u rest ih =>
    rw [List.foldl_cons,ih,mark,Std.HashMap.getD_alter]
    by_cases eq : u = k
    · simp [eq,←Std.HashMap.getD_eq_getD_getElem?,or_assoc]
      exact fun h _ => .inl h
    · simp [eq,Ne.symm eq]

private theorem push (rule : Rule) (h : Built g rs) : Built (g.add rule) (rs.push rule) := by
  have n : g.keys.size = rs.size := by simp [h.keys]
  constructor
  · simp [Network.add,h.keys]
  · intro k i
    change i ∈ (rule.2.foldl (mark g.keys.size) g.dependents).getD k [] ↔ Needs (rs.push rule) i k
    rw [marked,n,h.back,needs_push]
  · intro k i
    change i ∈ ([rule.1].foldl (mark g.keys.size) g.produces).getD k [] ↔ Produces (rs.push rule) i k
    rw [marked,n,h.forward,produces_push,List.mem_singleton,eq_comm (a:=k)]

private theorem grouped (s : Summaries) (g : Network) :
    s.foldl (fun net (name,rows) => rows.foldl (fun m (i,needs) => m.add ((name,i),needs)) net) g =
      (flatten s).foldl Network.add g := by
  induction s generalizing g with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨n,rs⟩ := x
    rw [List.foldl_cons,ih]
    simp only [flatten,List.flatMap_cons,List.foldl_append,names,List.foldl_map]

private theorem indexed (rules : List Rule) (ok : Built g rs) :
    Built (rules.foldl Network.add g) (rs.toList ++ rules).toArray := by
  induction rules generalizing g rs with
  | nil => simpa using ok
  | cons r rest ih => simpa [List.append_assoc] using ih (push r ok)

theorem built (s : Summaries) : Built (network s) (flatten s).toArray := by
  rw [network,grouped]
  exact indexed _ (empty _)

private theorem initial (g : Network) : i ∈ g.missing.flatten ↔
    ∃ k, i ∈ g.dependents.getD k [] ∧ g.produces.getD k [] = [] := by
  let take := fun a : Edge × List Nat => if (g.produces.getD a.1 []).isEmpty then some a.2 else none
  have eq : g.missing = (g.dependents.toList.filterMap take).reverse := by
    have rev (xs : List (List Nat)) : xs.foldl (fun todo x => x :: todo) [] = xs.reverse := by simp
    rw [Network.missing,Std.HashMap.fold_eq_foldl_toList,←rev,List.foldl_filterMap]
    congr 1
    funext acc a
    unfold take
    split <;> simp_all
  simp only [eq,List.mem_flatten,List.mem_reverse,List.mem_filterMap]
  constructor
  · rintro ⟨_,⟨⟨k,js⟩,mem,chosen⟩,in_⟩
    have stored := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
    simp [take] at chosen
    exact ⟨k,by simpa [Std.HashMap.getD_eq_getD_getElem?,stored,chosen.2] using in_,chosen.1⟩
  · rintro ⟨k,in_,no⟩
    rw [Std.HashMap.getD_eq_getD_getElem?] at in_
    cases hit : g.dependents[k]? <;> rw [hit] at in_
    · cases in_
    rename_i vs
    exact ⟨vs,⟨(k,vs),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit,by simp [take,no]⟩,in_⟩

theorem Built.missing (h : Built g rs) :
    i ∈ g.missing.flatten ↔ ∃ k, Needs rs i k ∧ ∀ j, ¬Produces rs j k := by
  rw [initial]
  apply exists_congr; intro k
  rw [h.back k i]
  simp only [←h.forward,List.eq_nil_iff_forall_not_mem]

end ViveProofs.Inputs
