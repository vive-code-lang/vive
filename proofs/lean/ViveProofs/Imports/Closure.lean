-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Reachable

namespace ViveProofs.Imports
open Vive.Source (reachableFiles)
open Vive.Source.Reachable

/-- A finite chain of imports in the captured file graph. -/
inductive Path (deps : Imports) (root : String) : String → Prop
  | here : Path deps root root
  | edge (from_ : Path deps root p) (linked : child ∈ deps.getD p []) : Path deps root child

/-- In a partially explored graph, the frontier contains every unresolved
    direct import of a visited node. Entries can repeat. -/
private structure Frontier (deps : Imports) (root : String) (seen : Paths) (todo : List String) : Prop where
  valid : ∀ p, p ∈ seen ∨ p ∈ todo → Path deps root p
  start : root ∈ seen ∨ root ∈ todo
  edge : ∀ p ∈ seen, ∀ child ∈ deps.getD p [], child ∈ seen ∨ child ∈ todo

private theorem Frontier.skip (h : Frontier deps root seen (p::todo)) (visited : seen.contains p) :
    Frontier deps root seen todo := by
  have eq (q : String) : (q ∈ seen ∨ q ∈ p::todo) ↔ (q ∈ seen ∨ q ∈ todo) := by
    rw [List.mem_cons]
    exact ⟨fun h => match h with
      | .inl old => .inl old
      | .inr (.inl eq) => .inl (eq.symm ▸ Std.HashSet.mem_iff_contains.mpr visited)
      | .inr (.inr more) => .inr more, Or.imp_right (Or.inr ·)⟩
  exact ⟨fun q mem => h.valid q ((eq q).mpr mem), (eq root).mp h.start,
    fun q mem t linked => (eq t).mp (h.edge q mem t linked)⟩

private theorem Frontier.advance (h : Frontier deps root seen (p::todo)) :
    Frontier deps root (seen.insert p) (deps.getD p [] ++ todo) := by
  have keep {q} (mem : q ∈ seen ∨ q ∈ p::todo) : q ∈ seen.insert p ∨ q ∈ deps.getD p [] ++ todo := by
    simp only [List.mem_cons] at mem
    rcases mem with old | rfl | rest <;> simp_all
  have fromRoot := h.valid p (.inr (List.mem_cons_self ..))
  refine ⟨?_,keep h.start,?_⟩
  · intro q present
    simp only [Std.HashSet.mem_insert,beq_iff_eq,List.mem_append] at present
    rcases present with (rfl | old) | linked | rest
    · exact fromRoot
    · exact h.valid q (.inl old)
    · exact fromRoot.edge linked
    · exact h.valid q (.inr (List.mem_cons_of_mem _ rest))
  · intro q mem child dependency
    simp only [Std.HashSet.mem_insert,beq_iff_eq] at mem
    rcases mem with rfl | old
    · exact .inr (List.mem_append_left _ dependency)
    · exact keep (h.edge q old child dependency)

private theorem Frontier.finish (h : Frontier deps root seen todo) : Frontier deps root (visit deps seen todo) [] := by
  induction seen,todo using visit.induct deps with
  | case1 seen => simpa [visit] using h
  | case2 seen p todo known ih => rw [visit,if_pos known]; exact ih (h.skip known)
  | case3 seen p todo fresh ih => rw [visit,if_neg fresh]; exact ih h.advance

/-- The production import closure contains exactly the paths reachable from
    the caller. The statement includes cycles, repeated edges and leaves
    absent from the dependency table. -/
theorem reachable_iff (deps : Imports) (file origin : String) :
    origin ∈ reachableFiles deps file ↔ Path deps file origin := by
  have start : Frontier deps file {} [file] := ⟨by simp [Path.here],by simp,by simp⟩
  have done_ : Frontier deps file (reachableFiles deps file) [] := start.finish
  constructor
  · intro mem
    exact done_.valid origin (.inl mem)
  · intro path
    induction path with
    | here => simpa using done_.start
    | edge _ link ih => simpa using done_.edge _ ih _ link

end ViveProofs.Imports
