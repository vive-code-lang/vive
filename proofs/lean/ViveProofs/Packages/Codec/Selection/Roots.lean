-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Selection.Generated
import ViveProofs.Packages.Codec.Selection.Reuse
import ViveProofs.Packages.Replay.Concrete
import Vive.Core.KeyLower.Workers
import ViveProofs.Surface.RootSelection

namespace ViveProofs.Packages.Codec.Select
open Vive.Core
open KeyLower

abbrev Product := Checked × Replay.Names

/-- A reused body keeps its source words. A reconstructed worker has
    the same newly reified source as its counterpart. -/
def selected (s : Product) : Product := if s.2.isEmpty then (graph s.1,[]) else s

private theorem emitted (none_ : sourceGraph? p all = .ok none) :
    (lowerInstances p n all false others imageLayout).map selected = lowerInstances p n all false others imageLayout := by
  cases h : lowerInstances p n all false others imageLayout with
  | error _ => rfl
  | ok s =>
    rcases lowerInstances_prune h with ⟨bad,_⟩ | ⟨_,img,_,_,made,_,eq,_⟩
    · contradiction
    have used : s.2.map Prod.fst = all := by rw [eq,Replay.labels made]; exact Replay.originals
    have named : ¬s.2.isEmpty := by
      intro blank
      have empty_ := List.isEmpty_iff.mp blank
      rw [←used,empty_,List.map_nil] at none_
      have read : sourceGraph? p [] = .ok (some {p with procs := []}) := rfl
      rw [read] at none_
      cases Except.ok.inj none_
    simp [selected,named,Except.map]

private def choose (p : Checked) (entry : String) (rest : List String) (mode : ImageLayout) (all : List ProcInstance) : Result Product := do
  if let some g ← sourceGraph? p all then return (g,[])
  lowerInstances p entry all false rest mode

private theorem chosen (tokens : Headers p) (all : List ProcInstance) :
    choose (graph p) entry rest imageLayout all = (choose p entry rest imageLayout all).map selected := by
  simp only [choose,reuse,generated tokens]
  cases hit : sourceGraph? p all with
  | error => rfl
  | ok opt =>
    cases opt with
    | some => rfl
    | none => exact (emitted hit).symm

theorem reachable_named (tokens : Headers p) (entry : String) :
    (graph p).reachableNamed entry = (p.reachableNamed entry).map selected := by
  change (concreteInstances (graph p) entry >>= choose (graph p) entry [] .entry) =
    (concreteInstances p entry >>= choose p entry [] .entry).map selected
  rw [concrete,map_then]
  exact congrArg (fun k => concreteInstances p entry >>= k) (funext (chosen tokens))

theorem prepared_roots (tokens : Headers p) (entry : String) :
    (graph p).prepareRoots entry = (p.prepareRoots entry).map selected := by
  rw [Surface.RootSelection.cached_eq,Surface.RootSelection.cached_eq]
  exact reachable_named tokens entry

theorem specialize_roots (tokens : Headers p) (roots : List String) :
    (graph p).specializeRoots roots imageLayout = (p.specializeRoots roots imageLayout).map selected := by
  cases roots with
  | nil => rfl
  | cons first rest =>
    simp only [Checked.specializeRoots,pick,then_map,params,instances]
    rw [map_then]
    congr 1
    funext _
    rw [map_then]
    exact congrArg (fun k => _ >>= k) (funext (chosen (entry:=first) (rest:=rest) tokens))

end ViveProofs.Packages.Codec.Select
