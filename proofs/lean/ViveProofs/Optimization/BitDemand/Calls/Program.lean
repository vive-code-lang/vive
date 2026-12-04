-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Selection
import ViveProofs.Optimization.BitDemand.Calls.FixedPoint

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Plans Formals program hasWide)
open WordFacts.Feedback (Unique)

structure Joint (g : Checked) (root : String) (fs : Formals) (plans : Plans) (s : Round g fs) : Prop where
  origin : stabilize (selected g root) (begin (selected g root) fs) = some s
  stable : Stable (selected g root) s
  plans : ∀ q ∈ g.procs, q.decl.nativeLeaf.isNone → plans[q.decl.name]? = s.plans.plans[q.decl.name]?

/-- Every published plan map comes from a single shared, stabilized
round or from independent local analyses with opaque inputs and
fully observed exits. An exhausted run uses the latter policy. -/
theorem outcome (names : Unique g) (root : String) (fs : Formals) :
    let plans := program g root fs
    Independent g fs plans ∨ ∃ s, Joint g root fs plans s := by
  dsimp only
  unfold program collected
  dsimp only
  split
  · exact .inl (narrow (by assumption))
  · split
    · exact .inl (solo names)
    · cases hit : stabilize (network g root (g.procs.filter hasWide)) (begin (network g root (g.procs.filter hasWide)) fs) with
      | none => exact .inl (solo names)
      | some s =>
        right
        refine ⟨s,hit,finalized names _ rfl hit,?_⟩
        intro q mem live
        exact finalLookup names mem live _

end ViveProofs.Optimization.BitDemand.Calls
