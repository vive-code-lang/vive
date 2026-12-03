-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Refresh

/-! The editor collects one representative of each issue from the set of open owners. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace Broadcast
open Vive.Editor State Returned
open Lean (Json)

abbrev Issues := Std.HashMap String (Array Json)
abbrev Owner := String × OpenFile

def entries (tab : Issues) (uri : String) := tab.getD uri #[]

def merge (tab : Issues) (f : Owner) : Issues :=
  match f.2.diagnostic with
  | none => tab
  | some (uri,report) =>
    let list := entries tab uri
    if list.contains report then tab else tab.insert uri (list.push report)

def collect (s : Server) := s.docs.toList.foldl merge {}

def contributed (s : Server) (uri : String) (j : Json) :=
  ∃ (k : String) (f : OpenFile), s.docs[k]? = some f ∧ f.diagnostic = some (uri,j)

def present (tab : Issues) (uri : String) (j : Json) := j ∈ entries tab uri

/-- JSON objects compare by their fields. Use the same comparison as
    the server when locating the representative of a repeated report. -/
def represented (tab : Issues) (uri : String) (j : Json) := ∃ p, present tab uri p ∧ (p = j ∨ (j == p))

def distinct (tab : Issues) := ∀ uri, (entries tab uri).toList.Pairwise (fun p q => (q == p) = false)

@[simp] theorem add_here {tab : Issues} : entries (tab.insert uri v) uri = v := Std.HashMap.getD_insert_self

@[simp] theorem add_else {tab : Issues} (diff : uri ≠ k) : entries (tab.insert uri v) k = entries tab k := by
  simp [entries,Std.HashMap.getD_insert,diff]

theorem previous {tab : Issues} (h : present tab uri j) : present (merge tab f) uri j := by
  simp only [merge]
  split
  · exact h
  rename_i key p _
  by_cases eq : key = uri
  · subst key; split
    · exact h
    · exact (by simpa only [present,add_here,Array.mem_push] using Or.inl h)
  · split <;> simpa [present,eq] using h

theorem contributed_one {tab : Issues} {f : Owner} (has : f.2.diagnostic = some (uri,j)) : represented (merge tab f) uri j := by
  simp only [merge,has]
  split
  · rename_i known
    obtain ⟨p,mem,eq⟩ := Array.contains_iff_exists_mem_beq.mp known
    exact ⟨p,mem,.inr eq⟩
  · exact ⟨j,by simp [present],.inl rfl⟩

theorem incoming (h : present (merge tab f) uri j) : present tab uri j ∨ f.2.diagnostic = some (uri,j) := by
  simp only [merge] at h
  split at h
  · exact .inl h
  rename_i key p src
  split at h
  · exact .inl h
  by_cases eq : key = uri
  · subst key
    rw [present,add_here,Array.mem_push] at h
    rcases h with old | rfl
    · exact .inl old
    · exact .inr src
  · left; simpa [present,eq] using h

theorem preserving (safe : distinct tab) : distinct (merge tab f) := by
  simp only [merge]
  split
  · exact safe
  rename_i key p src
  split
  · exact safe
  rename_i fresh
  intro k
  by_cases same : key = k
  · subst k
    simp only [add_here,Array.push,List.concat_eq_append,List.pairwise_append]
    refine ⟨safe _,by simp,?_⟩
    rintro a mem b single
    cases List.mem_singleton.mp single
    exact Bool.eq_false_iff.mpr (fun hit => fresh (Array.contains_iff_exists_mem_beq.mpr ⟨a,Array.mem_toList.mp mem,hit⟩))
  · rw [add_else same]; exact safe k


end Broadcast

end ViveProofs.Diagnostics.Editor
