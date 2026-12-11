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
private structure Frontier (deps : Imports) (roots : List String) (seen : Paths) (todo : List String) : Prop where
  valid : ∀ p, p ∈ seen ∨ p ∈ todo → ∃ root ∈ roots, Path deps root p
  start : ∀ root ∈ roots, root ∈ seen ∨ root ∈ todo
  edge : ∀ p ∈ seen, ∀ child ∈ deps.getD p [], child ∈ seen ∨ child ∈ todo

private theorem Frontier.skip (h : Frontier deps roots seen (p::todo)) (visited : seen.contains p) :
    Frontier deps roots seen todo := by
  have eq (q : String) : (q ∈ seen ∨ q ∈ p::todo) ↔ (q ∈ seen ∨ q ∈ todo) := by
    rw [List.mem_cons]
    exact ⟨fun h => match h with
      | .inl old => .inl old
      | .inr (.inl eq) => .inl (eq.symm ▸ Std.HashSet.mem_iff_contains.mpr visited)
      | .inr (.inr more) => .inr more, Or.imp_right (Or.inr ·)⟩
  exact ⟨fun q mem => h.valid q ((eq q).mpr mem), fun root mem => (eq root).mp (h.start root mem),
    fun q mem t linked => (eq t).mp (h.edge q mem t linked)⟩

private theorem Frontier.advance (h : Frontier deps roots seen (p::todo)) :
    Frontier deps roots (seen.insert p) (deps.getD p [] ++ todo) := by
  have keep {q} (mem : q ∈ seen ∨ q ∈ p::todo) : q ∈ seen.insert p ∨ q ∈ deps.getD p [] ++ todo := by
    simp only [List.mem_cons] at mem
    rcases mem with old | rfl | rest <;> simp_all
  have fromRoot := h.valid p (.inr (List.mem_cons_self ..))
  refine ⟨?_,fun root mem => keep (h.start root mem),?_⟩
  · intro q present
    simp only [Std.HashSet.mem_insert,beq_iff_eq,List.mem_append] at present
    rcases present with (rfl | old) | linked | rest
    · exact fromRoot
    · exact h.valid q (.inl old)
    · obtain ⟨root,mem,path⟩ := fromRoot
      exact ⟨root,mem,path.edge linked⟩
    · exact h.valid q (.inr (List.mem_cons_of_mem _ rest))
  · intro q mem child dependency
    simp only [Std.HashSet.mem_insert,beq_iff_eq] at mem
    rcases mem with rfl | old
    · exact .inr (List.mem_append_left _ dependency)
    · exact keep (h.edge q old child dependency)

private theorem Frontier.finish (h : Frontier deps roots seen todo) : Frontier deps roots (visit deps seen todo) [] := by
  induction seen,todo using visit.induct deps with
  | case1 seen => simpa [visit] using h
  | case2 seen p todo known ih => rw [visit,if_pos known]; exact ih (h.skip known)
  | case3 seen p todo fresh ih => rw [visit,if_neg fresh]; exact ih h.advance

/-- The closure contains exactly the names reached from one of the
    supplied roots. Repeated roots, leaves and cycles are allowed. -/
theorem visit_iff (deps : Imports) (roots : List String) (origin : String) :
    origin ∈ visit deps {} roots ↔ ∃ root ∈ roots, Path deps root origin := by
  have start : Frontier deps roots {} roots := by
    refine ⟨?_,by simp,by simp⟩
    intro p known
    exact ⟨p,by simpa using known,Path.here⟩
  have done_ := start.finish
  constructor
  · exact fun mem => done_.valid origin (.inl mem)
  · rintro ⟨root,mem,path⟩
    induction path with
    | here => simpa using done_.start root mem
    | edge _ link ih => simpa using done_.edge _ ih _ link

theorem reachable_iff (deps : Imports) (file origin : String) :
    origin ∈ reachableFiles deps file ↔ Path deps file origin := by
  simpa [reachableFiles] using visit_iff deps [file] origin

/-- A lookup can answer local and direct imports without walking the graph. -/
theorem imports_reachable (deps : Imports) (file origin : String) :
    (Vive.Source.importsFor deps file).contains origin = (reachableFiles deps file).contains origin := by
  simp only [Vive.Source.ImportPaths.contains,Vive.Source.importsFor,Thunk.get,Std.HashSet.contains_ofList]
  cases direct : (file :: deps.getD file []).contains origin with
  | false => simp
  | true =>
    have path : Path deps file origin := by
      rcases List.mem_cons.mp (List.contains_iff_mem.mp direct) with rfl | edge
      · exact .here
      · exact .edge .here edge
    simp only [Std.HashSet.mem_iff_contains.mp ((reachable_iff deps file origin).mpr path),Bool.true_or]

open Vive.Source (ExportSpan)

/-- Between the two bounds a lookup still consults the file graph. -/
structure Covers (s : ExportSpan) (hits : Nat → Prop) : Prop where
  inside : ∀ i, s.first ≤ i → i ≤ s.self → hits i
  outside : ∀ i, hits i → s.low ≤ i ∧ i ≤ s.self

theorem Covers.single (i : Nat) : Covers ⟨i,i,i⟩ (· = i) := by
  constructor <;> simp <;> omega

/-- Adding a dependency in component order preserves both lookup answers.
    This argument needs no assumption about the order among siblings. -/
theorem Covers.add (outer : Covers s a) (child : Covers d b) (earlier : d.self ≤ s.self) :
    Covers (s.add d) (fun i => a i ∨ b i) := by
  constructor
  · intro i lo hi
    by_cases inSelf : s.first ≤ i
    · exact .inl (outer.inside i inSelf hi)
    · simp only [ExportSpan.add] at lo
      split at lo
      · exact .inr (child.inside i (by omega) (by omega))
      · contradiction
  · rintro i (hit | hit)
    · have h := outer.outside i hit
      simp only [ExportSpan.add]
      omega
    · have h := child.outside i hit
      simp only [ExportSpan.add]
      omega

end ViveProofs.Imports
