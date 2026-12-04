-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Lexical.Certificate
import ViveProofs.Expressions.Progress.Inputs

namespace ViveProofs.Scheduling.Lexical
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open FrameOccupancy.Composition (Inputs)

namespace Certificate
variable (c : Certificate src p name target denials nominal encoding)

theorem typed (ok : aligned c.proc xs) : Inputs p.records c.proc.decl (arguments c.proc xs) :=
  ViveProofs.Expressions.Progress.typed c.lexical ok

/-- Extra memory assumptions of the interference proof. For
    read-only workers this predicate is identically true. -/
def memory (xs : Actuals) (m : Memory) := c.parallel.plan.input c.proc (arguments c.proc xs) m

def assumptions (xs : Actuals) (m : Memory) :=
  requires nominal c.lexical.entry.defn.decl xs (c.memory xs m)

theorem accepts (ok : aligned c.proc xs) (m : c.assumptions xs mem) : c.input xs mem := by
  obtain ⟨d,m⟩ := requirements.mp m
  refine requirements.mpr ⟨d,?_⟩
  unfold ViveProofs.Concurrency.Interference.Certificate.input
  rw [c.same]
  exact ⟨c.typed ok,m⟩

open ViveProofs.Concurrency
open Interleaving

def unrestricted := c.parallel.plan.unrestricted c.proc

theorem any_memory (ok : c.unrestricted) : c.memory xs mem :=
  Interference.Plan.any_memory ok

theorem separate (apart : Hosted.ExclusiveArgs p.records c.proc (arguments c.proc xs)) : c.memory xs mem := by
  unfold memory
  cases c.parallel.plan <;> first | trivial | exact apart

end Certificate

end ViveProofs.Scheduling.Lexical
