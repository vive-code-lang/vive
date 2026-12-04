-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Paths

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Vive.Analysis.Reachable

/-- To justify an obligation at a physical slot, inspect every
predecessor and request what has to hold at that predecessor.
The same traversal handles SSA values and declared package ranges. -/
structure Backward (α : Type) where
  pc : α → Nat
  describe : α → String
  initial : α → Prop
  edge : Nat → Exit → α → List α → Prop
  base : ∀ d, Option (PLift (initial d))
  prior : ∀ pc exit d, Option {deps // edge pc exit d deps}
  weaken : ∀ {pc exit d deps more}, edge pc exit d deps → (∀ x ∈ deps, x ∈ more) → edge pc exit d more

namespace Backward
variable {α : Type} (check : Backward α) (path : Paths c)

private def Receives (d : α) (xs : List Parent) (deps : List α) :=
  ∀ a ∈ xs, check.edge a.1 a.2 d deps

private def collect (d : α) (via : List Parent) : Except String {deps // check.Receives d via deps} :=
  match via with
  | [] => .ok ⟨[],by simp [Receives]⟩
  | (pc,exit) :: rest => do
    let some ⟨ds,src⟩ := check.prior pc exit d
      | throw s!"unresolved {check.describe d} at {check.pc d} from {pc} {repr exit}"
    let ⟨ts,tail⟩ ← collect d rest
    return ⟨ds ++ ts,by
      intro p mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact check.weaken src (fun _ m => List.mem_append_left _ m)
      · exact check.weaken (tail _ later) (fun _ m => List.mem_append_right _ m)⟩

structure From (d : α) (deps : List α) : Prop where
  initial : check.pc d = 0 → check.initial d
  edge : ∀ pc ∈ path.live, ∀ exit, (check.pc d,exit) ∈ arcs c pc → check.edge pc exit d deps

private def entry (d : α) : Except String (PLift (check.pc d = 0 → check.initial d)) :=
  if at_ : check.pc d = 0 then
    match check.base d with
    | some h => .ok ⟨fun _ => h.down⟩
    | none => .error s!"unresolved initial {check.describe d}"
  else .ok ⟨fun h => (at_ h).elim⟩

private def one (d : α) : Except String {deps // check.From path d deps} := do
  let root ← check.entry d
  let ⟨ts,all⟩ ← check.collect d (path.index.getD (check.pc d) [])
  return ⟨ts,root.down,fun pc at_ _ arc => all _ (path.parents pc at_ _ arc)⟩

structure Closed (roots : List α) where
  needs : List α
  contains : ∀ d ∈ roots, d ∈ needs
  from_ : ∀ d ∈ needs, check.From path d needs

def close [BEq α] [Hashable α] [LawfulBEq α] (roots : List α) : Except String (check.Closed path roots) :=
  let prior := fun d => (check.one path d).map Subtype.val
  match ran : reachableFromRoots roots prior with
  | .error e => .error e
  | .ok needs =>
    have holds := (reachableFromRoots_exact ran).2
    .ok ⟨needs,fun d need => (holds.1 d).mpr (.root need),by
      intro d hit
      obtain ⟨ds,get,sub⟩ := holds.2 d hit
      unfold prior at get
      cases e : check.one path d <;> simp [e,Except.map] at get
      rename_i out
      cases get
      exact ⟨out.property.initial,fun pc at_ exit h => check.weaken (out.property.edge pc at_ exit h) sub⟩⟩

end Backward

end ViveProofs.Optimization.WordFacts.Physical
