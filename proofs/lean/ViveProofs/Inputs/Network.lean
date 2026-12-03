-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Accounting

/-! Linking the planner's reverse incidence table to its source
    groups and to the forward requirements of a numbered rule. -/
namespace ViveProofs.Inputs
open Vive.Core.FormalPlan

def names (name : String) (rules : Rules) := rules.map fun (i,deps) => ((name,i),deps)
def flatten (s : Summaries) := s.flatMap fun (name,rules) => names name rules

def Back (rs : Rows) (table : Incidence) := ∀ k i, i ∈ table.getD k [] ↔ Needs rs i k

structure Built (g : Network) : Prop where
  back : Back g.rules g.dependents
  count : Counted g.rules (fun _ => True) g.counts
  positive : ∀ k, g.counts.contains k ↔ g.counts.getD k 0 ≠ 0

private theorem empty : Built {} :=
  ⟨by simp [Back,Needs],fun _ => ⟨[],by simp,by simp,by simp [Produces]⟩,by simp⟩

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

private theorem push (g : Network) (rule : Rule) (h : Built g) : Built (g.add rule) := by
  refine ⟨?_,h.count.extend rule,?_⟩
  · intro k i
    rw [Network.add]
    dsimp only
    rw [marked,h.back,needs_push]
  · intro k
    unfold Network.add
    dsimp only
    rw [Std.HashMap.getD_alter,Std.HashMap.contains_alter]
    by_cases eq : rule.1 = k <;> simp [eq,h.positive]

private theorem grouped (s : Summaries) (g : Network) :
    s.foldl (fun net (name,rows) => rows.foldl (fun m (i,needs) => m.add ((name,i),needs)) net) g =
      (flatten s).foldl Network.add g := by
  induction s generalizing g with
  | nil => rfl
  | cons x t ih =>
    obtain ⟨n,rs⟩ := x
    rw [List.foldl_cons,ih]
    simp only [flatten,List.flatMap_cons,List.foldl_append,names,List.foldl_map]

private theorem indexed (rules : List Rule) (g : Network) (ok : Built g) :
    let next := rules.foldl Network.add g
    next.rules.toList = g.rules.toList ++ rules ∧ Built next := by
  dsimp only
  induction rules generalizing g with
  | nil => exact ⟨by simp,ok⟩
  | cons x rest ih =>
    rw [List.foldl_cons]
    obtain ⟨eq,ready⟩ := ih _ (push g x ok)
    exact ⟨by simpa [Network.add,List.append_assoc] using eq,ready⟩

theorem built (s : Summaries) : (network s).rules.toList = flatten s ∧ Built (network s) := by
  rw [network,grouped]
  exact indexed _ _ empty

def Enabled (rs : Rows) (s : Frontier) := supports rs (live s)

theorem ready {g : Network} (m : Produces g.rules i k) : live g.start i := by
  simp [Network.start,live,m.bound]

theorem waiting {g : Network} (h : Built g) (m : Needs g.rules i k) :
    Enabled g.rules g.start k ∨ k ∈ g.start.pending := by
  by_cases a : g.counts.contains k
  · exact .inl (h.count.start.present.mp ((h.positive k).mp a))
  · have slot := (h.back k i).mpr m
    rw [Std.HashMap.getD_eq_getD_getElem?] at slot
    cases e : g.dependents[k]? <;> rw [e] at slot
    · cases slot
    rename_i vs
    exact .inr (List.mem_filterMap.mpr ⟨(k,vs),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e,by simp [a]⟩)

theorem pending {g : Network} (h : Built g) (m : k ∈ g.start.pending) : ¬Enabled g.rules g.start k := by
  obtain ⟨⟨key,_⟩,_,yes⟩ := List.mem_filterMap.mp m
  dsimp only at yes
  split at yes
  · cases yes
  · rename_i absent
    cases Option.some.inj yes
    exact fun ok => absent ((h.positive _).mpr (h.count.start.present.mpr ok))

end ViveProofs.Inputs
