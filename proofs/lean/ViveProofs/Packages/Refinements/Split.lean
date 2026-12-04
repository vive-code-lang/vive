-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Refinements.Interface
import Vive.ControlFlow.ReachProof

namespace ViveProofs.Packages.Refinements
open Vive.Core Vive.Compiler.Package

open Refinement (Contracts)
open SSA.WordFacts Vive.ControlFlow

abbrev cacheTable (ctx : Context) := ((decisions ctx).run {}).1
abbrev outgoing (q : CheckedProc) (total : Std.HashSet String) (rules : Contracts) (ctx : Context) :=
  Refinement.targets q total rules (cacheTable ctx) (caps q)
abbrev Path (q : CheckedProc) (total : Std.HashSet String) (rules : Contracts) (ctx := context q) :=
  Vive.ControlFlow.Path (children (outgoing q total rules ctx))

variable {q : CheckedProc} {pc : Nat} {total : Std.HashSet String} {rules : Contracts} {ctx : Context}

private theorem found (loc : q.code[pc]? = some ins) : q.code[pc]! = ins := by simp [getElem!_def,loc]

private theorem accepted (loc : q.code[pc]? = some ins) : (outgoing q total rules ctx pc).isSome ↔ ins ≠ .fault := by
  unfold outgoing Refinement.targets
  rw [found loc]
  dsimp only
  split <;> simp_all

/-- Exact contract of the producer's depth-first walk over its
selected word and call continuations. -/
theorem split_iff : checkSplit q c ctx total rules = .ok () ↔
    ∀ pc, Path q total rules ctx pc → pc < q.code.size ∧ q.code[pc]? ≠ some .fault := by
  unfold checkSplit
  change (match reachableWith q.code.size (outgoing q total rules ctx) with
    | .ok _ => Except.ok ()
    | .error pc => .error _) = .ok () ↔ _
  cases eq : reachableWith q.code.size (outgoing q total rules ctx) with
  | ok bits =>
    obtain ⟨body,valid⟩ := reachableWith_exact eq
    refine ⟨fun _ pc p => ⟨body.bounded p,?_⟩,fun _ => rfl⟩
    intro h
    exact (accepted h).mp (valid _ ((body.marked _).mpr p)) rfl
  | error pc =>
    obtain ⟨path,why⟩ := reachableWith_error eq
    refine ⟨fun h => by contradiction,fun h => ?_⟩
    obtain ⟨within,no⟩ := h pc path
    have loc := Array.getElem?_eq_getElem (xs := q.code) within
    rcases why with beyond|none_
    · omega
    · have good := (accepted (ctx := ctx) (rules := rules) (total := total) loc).mpr (by simpa [loc] using no)
      simp [none_] at good

end ViveProofs.Packages.Refinements
