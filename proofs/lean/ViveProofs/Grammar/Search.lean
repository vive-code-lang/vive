-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Chart.Solve
import ViveProofs.Grammar.Chart.Complete

/-!
# Complete token recognition

The chart explores references and repetitions on demand and keeps one
witness per endpoint. Opening a site decreases the number of unvisited
sites in the current pass. Repeating a pass decreases the number of
undiscovered endpoints. Both measures are erased. A failed search leaves
a closed chart, which covers every finite derivation of the requested
production, including nullable and left-recursive ones.
-/
namespace ViveProofs.Grammar

private def propose (c : Chart.Input α) : Option (Chart.At (Chart.initial c)) :=
  Chart.solve (Chart.problem c) (Chart.initial c) c.steps.size

private theorem found {c : Chart.Input α} {s : Chart.At (Chart.initial c)} (h : propose c = some s) :
    Path c.steps 0 (s.prepend []) c.steps.size ∧ check c.rules c.vocab c.root (s.prepend []) s.tree := by
  have stop : s.stop.val = c.steps.size := Chart.endpoint h
  exact ⟨stop ▸ s.route, s.checked⟩

private theorem not_found {c : Chart.Input α} (h : propose c = none)
    (path : Path c.steps 0 xs c.steps.size) (d : Derives c.rules c.vocab c.root xs) : False := by
  obtain ⟨lookup, candidates, got, closed, missing⟩ := Chart.excludes h
  obtain ⟨x,m,eq⟩ := closed.complete got d path
  exact missing x m eq

/-- Find a tree along a token path from position zero to the final
    position. Edges can share endpoints and the graph may have cycles. -/
def searchPath (g : Rules) (v : Vocabulary α) (r : Rule)
    (steps : Steps α) : Option (Tree × List α) :=
  (propose (Chart.input g v r steps)).map Chart.Span.output

theorem searchPath_sound (h : searchPath g v r steps = some (tree, xs)) :
    Path steps 0 xs steps.size ∧ check g v r xs tree := by
  unfold searchPath at h
  cases eq : propose (Chart.input g v r steps) with
  | none => simp [eq] at h
  | some x =>
    simp only [eq, Option.map_some, Option.some.injEq, Chart.Span.output, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact found eq

theorem searchPath_iff : (searchPath g v r steps).isSome ↔
    ∃ xs, Path steps 0 xs steps.size ∧ Derives g v r xs := by
  unfold searchPath
  cases eq : propose (Chart.input g v r steps) with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,p,d⟩; exact (not_found eq p d).elim
  | some s =>
    obtain ⟨p,d⟩ := found eq
    exact ⟨fun _ => ⟨_,p,check_sound d⟩, fun _ => rfl⟩

/-- Recognize the entire token stream and return a derivation tree. -/
def search (g : Rules) (v : Vocabulary α) (r : Rule) (tokens : List α) : Option Tree :=
  (propose (Chart.input g v r (linear tokens))).map (·.tree)

theorem search_check (h : search g v r xs = some tree) : check g v r xs tree := by
  unfold search at h
  cases eq : propose (Chart.input g v r (linear xs)) with
  | none => simp [eq] at h
  | some s =>
    obtain ⟨p, valid⟩ := found eq
    simp only [eq, Option.map_some, Option.some.injEq] at h
    have same : s.tree = tree := Option.some.inj h
    have words : s.prepend [] = xs := path_linear_iff.mp p
    rw [same, words] at valid
    exact valid

/-- A tree is found exactly for the languages of the EBNF inductive
    rules, with no restriction on ambiguity or recursive productions. -/
theorem search_iff : (search g v r xs).isSome ↔ Derives g v r xs := by
  have h := searchPath_iff (g := g) (v := v) (r := r) (steps := linear xs)
  simp only [path_linear_iff, exists_eq_left] at h
  unfold searchPath at h
  unfold search
  cases result : propose (Chart.input g v r (linear xs)) <;> simpa [result] using h

instance (g : Rules) (v : Vocabulary α) (r : Rule) (xs : List α) :
    Decidable (Derives g v r xs) := decidable_of_iff _ search_iff

end ViveProofs.Grammar
