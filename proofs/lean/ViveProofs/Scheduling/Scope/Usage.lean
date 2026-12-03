-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Blocks

/-! S-TASK-001. The production inference pass tracks each pending
    observation by its lexical name. Independently interpret the
    observation sequence of every path through the source syntax.
    Paths account for short-circuiting, matches and propagation.
    The number of uses on a continuing path is exactly the decrease
    in the pending set. An explicit return settles every live name.
    At each task scope the complete path is a permutation of its
    distinct child observations. Nested scopes account for their
    own observation names independently. -/
namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface
open ViveProofs.Parser (Reads)

theorem continued (ok : Reads (Elaboration.expression e ctx) s val t) (depth_ : s.taskDepth ≤ s.inside)
    (path : ofExpr e names .next) (name : String) :
    owed s name = names.count name + owed t name :=
  ((expression e ctx).success ok).history depth_ |>.counts path (.inr (.inl rfl)) name

theorem propagated (ok : Reads (Elaboration.expression e ctx) s val t) (depth_ : s.taskDepth ≤ s.inside)
    (path : ofExpr e names .returned) (name : String) :
    owed s name = names.count name :=
  ((expression e ctx).success ok).history depth_ |>.counts path (.inr (.inr rfl)) name

theorem at_most_once (ok : Reads (Elaboration.expression e ctx) s val t) (depth_ : s.taskDepth ≤ s.inside)
    (path : ofExpr e names exit_) (name : String) : names.count name ≤ 1 := by
  have law := ((expression e ctx).success ok).history depth_
  by_cases same : accessible s
  · have count := law.counts path (.inl same) name
    have cap : owed s name ≤ 1 := by unfold owed; split <;> omega
    omega
  · simp [law.deeper same path]

end ViveProofs.Scheduling.Scope.Usage
