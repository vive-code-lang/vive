-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Watching.Roots

/-! The union-find event emitted for a new equality describes
    the unresolved representative of every variable exactly.
    Rank-based joins move the retired root's whole class, and
    acquiring a concrete type retires it. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

def revise (event : Update) (before : Option Var) :=
  match event with
  | .unchanged => before
  | .typed r => if before = some r then none else before
  | .joined r s => if before = some s then some r else before

private def winner (f : Forest) (i j : Var) := if parent f.nodes i == i then Update.joined i j else Update.joined j i

private theorem left {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j) (bound : j < f.nodes.size)
    (l : (cell f.nodes i).type = none) (r : (cell f.nodes j).type = none) (v : Var) :
    live (f.link j i a) v = revise (winner (f.link j i a) i j) (live f v) := by
  have same : parent (f.link j i a).nodes i = i := redirect_target a
  rw [linked b a bound r,own a]
  simp [l,revise,winner,same]

private theorem right {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j) (bound : i < f.nodes.size)
    (ne : i ≠ j) (l : (cell f.nodes i).type = none) (r : (cell f.nodes j).type = none) (v : Var) :
    live (f.link i j b) v = revise (winner (f.link i j b) i j) (live f v) := by
  have moves : parent (f.link i j b).nodes i = j := by simp [Forest.link,redirect_parent,bound]
  rw [linked a b bound l,own b]
  simp [r,revise,winner,moves,Ne.symm ne]

private theorem pair {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j) (hi : i < f.nodes.size)
    (hj : j < f.nodes.size) (ne : i ≠ j) (l : (cell f.nodes i).type = none) (r : (cell f.nodes j).type = none) (v : Var) :
    let g := (f.join i j a b).1
    live g v = revise (winner g i j) (live f v) := by
  unfold Forest.join
  dsimp only
  split
  · have other : Fixed (f.raise i).nodes j := ((raise_paths f i) (.root b)).fixed
    have bound : j < (f.raise i).nodes.size := by simpa [Forest.raise] using hj
    rw [left (raised a) other bound (by rwa [raise_types]) (by rwa [raise_types]),raised_live]
  split
  · exact left a b hj l r v
  · exact right a b hi ne l r v

private def event (f : Forest) (i j : Var) (g : Forest) :=
  let left := (cell f.nodes i).type.isSome
  let right := (cell f.nodes j).type.isSome
  if i == j || (left && right) then Update.unchanged
  else if left then .typed j
  else if right then .typed i
  else winner g i j

private def combine (f : Forest) (i j : Var) (a : Fixed f.nodes i) (b : Fixed f.nodes j) : Forest × Update :=
  match f.union i j a b with
  | .error clash => (clash.state,.unchanged)
  | .ok g => (g,event f i j g)

private theorem combined {f : Forest} (a : Fixed f.nodes i) (b : Fixed f.nodes j) (hi : i < f.nodes.size)
    (hj : j < f.nodes.size) (v : Var) :
    let out := combine f i j a b
    live out.1 v = revise out.2 (live f v) := by
  by_cases same : i = j
  · simp [combine,Forest.union,same,event,revise]
  simp only [combine,Forest.union,beq_iff_eq,same,↓reduceIte]
  cases l : (cell f.nodes i).type <;> cases r : (cell f.nodes j).type
  · simpa [event,l,r,same] using pair a b hi hj same l r v
  · simp [event,l,r,same,linked a b hi l,own b,revise]
  · simp [event,l,r,same,linked b a hj r,own a,revise]
  · rename_i x y
    by_cases h : x = y <;> simp [h,event,l,r,revise]

theorem learns (f : Forest) (bound : Bounded f.nodes) (hi : i < f.nodes.size) (hj : j < f.nodes.size) (v : Var) :
    live (f.learn i j).1 v = revise (f.learn i j).2 (live f v) := by
  let x := f.find i
  let y := x.forest.find j
  let a : Fixed y.forest.nodes x.index := (y.trace.same (.root x.fixed)).fixed
  have l : x.index < y.forest.nodes.size := by rw [y.trace.size,x.trace.size]; exact bound x.trace.source hi
  have r : y.index < y.forest.nodes.size := by
    rw [y.trace.size]
    exact x.preserves.bounded bound y.trace.source (by rw [x.trace.size]; exact hj)
  have motion := combined a y.fixed l r v
  rw [compressed y,compressed x] at motion
  exact motion

end ViveProofs.Inference.Discovery.Watching
