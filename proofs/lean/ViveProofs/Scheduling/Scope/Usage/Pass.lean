-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.State

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration (Problem Solve atSite)
open Parser (Reads reads_bind)
open Effects.Generation (Relates)
open scoped Effects.Generation

namespace Checks
variable {m : Solve α} {f : α → Solve β}

theorem followed (pre : Checks a m keep) (post : ∀ x, Checks b (f x) keep) :
    Checks (Usage.followed a b) (m >>= f) keep := by
  constructor
  intro _ _ _ h
  obtain ⟨x,_,first,last⟩ := (reads_bind ..).mp h
  exact (pre.success first).followed ((post x).success last)

theorem before (pre : Still m keep) (post : ∀ x, Checks b (f x) keep) : Checks b (m >>= f) keep := by
  simpa using followed pre post

theorem after (pre : Checks a m keep) (post : ∀ x, Still (f x) keep) : Checks a (m >>= f) keep := by
  simpa using followed pre post

theorem forget (h : Checks a m keep) : Checks a m false := ⟨fun ok => (h.success ok).forget⟩

theorem failed (site code msg) : Checks a (atSite (α := α) site code msg) keep :=
  ⟨fun h => (atSite_failed h).elim⟩

/-- A rejected read cannot enter its continuation. -/
theorem reject {k : α → Solve β} : Checks p (atSite s code msg >>= k) keep :=
  ⟨fun bad => by cases bad⟩

theorem error_ (e : String) : Checks a (throw e : Solve α) keep := by
  constructor
  intro _ _ _ h
  cases h
end Checks

theorem Still.pure (x : α) : Still (pure x) keep := Relates.pure _
theorem Still.get : Still get keep := Relates.get
theorem Still.lift (x : Except String α) : Still (liftM x) keep := Relates.lift _

register_simp_attr usage_steps

scoped macro "preserve" : tactic => `(tactic|
  repeat' first
    | (intro)
    | with_reducible exact Checks.reject
    | with_reducible apply Relates.bind
    | (simp only [usage_steps]; done)
    | with_reducible exact Follows.copy rfl rfl rfl
    | with_reducible exact Follows.changes rfl rfl
    | flow_step Relates.bind)

scoped macro "usage_step" : tactic => `(tactic|
  first
    | (intro)
    | with_reducible exact Checks.reject
    | with_reducible apply Relates.choose
    | with_reducible apply Relates.dependent
    | with_reducible apply_assumption (config := { exfalso := false })
    | with_reducible apply Relates.discard
    | with_reducible apply Relates.map
    | (with_reducible apply Checks.before; case pre => preserve)
    | (with_reducible apply Checks.after; case post => preserve)
    | (simp only [usage_steps]; done)
    | with_reducible apply Checks.followed
    | simp only
    | split)

end ViveProofs.Scheduling.Scope.Usage
