-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Relations
import Vive.Analysis.Reachable

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Vive.Analysis.Reachable
abbrev Parent := Nat × Exit
abbrev Index := Std.HashMap Nat (List Parent)
def arcs (c : Context) (pc : Nat) := (c.p.graph.sites[pc]?).elim [] (fun site => successors site.lower)

private def outgoing (c : Context) (pc : Nat) : Except String (List Nat) :=
  .ok ((arcs c pc).map Prod.fst)

structure Paths (c : Context) where
  live : List Nat
  index : Index
  first : 0 ∈ live
  closed : ∀ pc ∈ live, ∀ arc ∈ arcs c pc, arc.1 ∈ live
  parents : ∀ pc ∈ live, ∀ arc ∈ arcs c pc, (pc,arc.2) ∈ index.getD arc.1 []

private def add (index : Index) (pair : Nat × Parent) := index.insert pair.1 (pair.2 :: index.getD pair.1 [])

private theorem covered (rows : List (Nat × Parent)) (index : Index) (entry : (dst,p) ∈ rows ∨ p ∈ index.getD dst []) :
    p ∈ (rows.foldl add index).getD dst [] := by
  induction rows generalizing index with
  | nil => simpa using entry
  | cons row rest ih =>
    apply ih
    simp only [List.mem_cons] at entry
    rcases entry with (rfl | there) | prior
    · right; simp [add]
    · exact .inl there
    · right
      rw [add,Std.HashMap.getD_insert]
      split
      · rename_i same
        rw [beq_iff_eq.mp same]
        exact .tail _ prior
      · exact prior

private def reverse (c : Context) (live : List Nat) :=
  live.flatMap fun pc => (arcs c pc).map fun (dst,exit) => (dst,(pc,exit))

def paths (c : Context) : Except String (Paths c) :=
  match run : reachableFromRoots [0] (outgoing c) with
  | .error e => .error e
  | .ok live =>
    have reached := (reachableFromRoots_exact run).2
    .ok {
      live, index := (reverse c live).foldl add {},
      first := (reached.1 0).mpr (.root (.head _))
      closed := by
        intro pc at_ a mem
        obtain ⟨cs,eq,found⟩ := reached.2 pc at_
        cases eq
        exact found _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
      parents := fun pc at_ a mem => covered _ _ (.inl (List.mem_flatMap.mpr ⟨pc,at_,List.mem_map.mpr ⟨a,mem,rfl⟩⟩)) }

theorem located {c : Context} {pc : Nat} (site : c.p.graph.sites[pc]? = some s) : here c pc = s := by
  simp [here,getElem!_def,site]

end ViveProofs.Optimization.WordFacts.Physical
