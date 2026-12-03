-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Positions

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open Effects.Generation (Relates)

theorem Checks.return_ : Checks return_ (settled site) keep := by
  constructor
  intro s _ t h
  obtain ⟨ok,rfl⟩ := settled_iff.mp h
  exact ⟨.refl,fun _ => .exit (fun _ => owed_empty ok) (by decide)⟩

theorem Checks.propagate : Checks (either idle Usage.return_) (settled site) keep := by
  constructor
  intro _ _ _ h
  have ok := (Checks.return_ (keep := keep)).success h
  have stay := (settled_still (keep := keep) _).success h
  exact ⟨ok.frame,fun e => (stay.history e).either (ok.history e)⟩

/-- A short-circuit right operand must consume the same live
    names on the continuing path as skipping it. -/
theorem optional {tail : Solve α} (use_ : Checks p op) (last : Still tail) :
    Checks (either idle p) (do
      let before := (← get).pending
      discard op
      samePending site before
      tail) := by
  constructor
  intro s x t ok
  change Reads (discard op >>= fun _ => samePending site s.pending >>= fun _ => tail) s x t at ok
  obtain ⟨_,u,got,next⟩ := (reads_bind ..).mp ok
  obtain ⟨_,_,eq,run⟩ := (reads_bind ..).mp next
  obtain ⟨same,rfl⟩ := samePending_iff.mp eq
  have used := (Relates.discard use_).success got
  have credit : owed s = owed u := owed_eq same
  have step : Follows true (either idle p) s u := ⟨used.frame,fun e =>
    (show Balanced (accessible s) idle (owed s) (owed u) from credit ▸ .idle).either (used.history e)⟩
  simpa using step.followed (last.success run)

scoped macro "test_position" : tactic => `(tactic|
  (with_reducible apply tested
   case' yes => intro eq; simp only [eq,before_idle,after_idle,↓reduceIte]
   case' no => simp only [Bool.false_eq_true,↓reduceIte]))

end ViveProofs.Scheduling.Scope.Usage
