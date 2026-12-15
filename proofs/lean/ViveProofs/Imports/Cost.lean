-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Imports.Closure

namespace ViveProofs.Imports
open Vive.Source (reachableFiles)
open Vive.Source.Reachable (Imports Paths)
open Vive.Analysis.Reachable (visit)

/-- The number of import edges out of the visited files, counting repeated
    entries in the recorded adjacency lists. -/
private def weight (deps : Imports) (visited : Paths) : List String → Nat
  | [] => 0
  | p::rest => (if visited.contains p then (deps.getD p []).length else 0) + weight deps visited rest

def edges (deps : Imports) (visited : Paths) := weight deps visited deps.keys

private theorem empty (keys : List String) : weight deps {} keys = 0 := by
  induction keys <;> simp_all [weight]

private theorem moved (distinct : keys.Nodup) (fresh : visited.contains k ≠ true) :
    weight deps (visited.insert k) keys =
    weight deps visited keys + (if k ∈ keys then (deps.getD k []).length else 0) := by
  induction keys with
  | nil => simp [weight]
  | cons name rest ih =>
    obtain ⟨own,tail⟩ := List.nodup_cons.mp distinct
    simp only [weight,ih tail,Std.HashSet.contains_insert]
    by_cases same : k = name
    · subst name
      simp [own,fresh,Nat.add_comm]
    · simp [same,Nat.add_assoc]

private theorem added (fresh : visited.contains k ≠ true) :
    edges deps (visited.insert k) = edges deps visited + (deps.getD k []).length := by
  have distinct : deps.keys.Nodup := by
    simpa [List.Nodup] using (Std.HashMap.distinct_keys (m := deps))
  rw [edges,moved distinct fresh,edges]
  by_cases key : k ∈ deps
  · simp [key]
  · simp [Std.HashMap.getD_eq_fallback key]

/-- Count one pop for each file removed from the production worklist. -/
inductive Pops (deps : Imports) : Paths → List String → Paths → Nat → Prop
  | done : Pops deps seen [] seen 0
  | skip (known : seen.contains p) (rest : Pops deps seen todo out n) : Pops deps seen (p::todo) out (n+1)
  | open_ (fresh : seen.contains p ≠ true) (rest : Pops deps (seen.insert p) ((deps.getD p []).reverseAux todo) out n) :
      Pops deps seen (p::todo) out (n+1)

theorem runs (deps : Imports) (seen : Paths) (todo : List String) : ∃ n, Pops deps seen todo (visit deps seen todo) n := by
  induction seen,todo using Vive.Analysis.Reachable.visit.induct deps with
  | case1 seen => rw [visit]; exact ⟨_,.done⟩
  | case2 seen p todo known ih =>
    rw [visit,if_pos known]
    exact ⟨_,.skip known ih.choose_spec⟩
  | case3 seen p todo fresh ih =>
    rw [visit,if_neg fresh]
    exact ⟨_,.open_ fresh ih.choose_spec⟩

theorem Pops.work (h : Pops deps seen todo out n) :
    out = visit deps seen todo ∧ n + edges deps seen = todo.length + edges deps out := by
  induction h with
  | done => simp [visit]
  | skip known _ ih =>
    refine ⟨by rw [visit,if_pos known,← ih.1],?_⟩
    simp only [List.length_cons]
    omega
  | open_ fresh _ ih =>
    refine ⟨by rw [visit,if_neg fresh]; exact ih.1,?_⟩
    rw [added fresh,List.reverseAux_eq,List.length_append,List.length_reverse] at ih
    simp only [List.length_cons]
    omega

/-- The root contributes one initial pop. Every reachable import edge
    contributes one more, including back edges and repeated imports. -/
theorem work_iff (deps : Imports) (file : String) :
    Pops deps {} [file] out n ↔ out = reachableFiles deps file ∧ n = 1 + edges deps out := by
  have initial : edges deps {} = 0 := empty _
  constructor
  · intro h
    simpa [reachableFiles,Vive.Source.Reachable.visit,initial] using h.work
  · rintro ⟨rfl,rfl⟩
    obtain ⟨n,h⟩ := runs deps {} [file]
    have eq : n = 1 + edges deps (reachableFiles deps file) := by
      simpa [reachableFiles,Vive.Source.Reachable.visit,initial] using h.work.2
    rw [← eq]
    exact h

end ViveProofs.Imports
