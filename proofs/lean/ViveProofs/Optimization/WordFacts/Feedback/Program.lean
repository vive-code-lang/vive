-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Feedback.Projection
import ViveProofs.Optimization.WordFacts.Feedback.Lookup
import Vive.Core.Optimize.BitDemand.Calls

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

variable {q : CheckedProc} {g : Checked} {seeds : BitDemand.Formals}

theorem issued (h : BitDemand.Issued g seeds name plan) (unq : Unique g) (mem : q ∈ g.procs)
    (eq : q.decl.name = name) (live : q.decl.nativeLeaf.isNone) :
    Valid (contextOf q (seeds q.decl.name)) plan := by
  cases h with
  | fallback hit =>
    rw [←eq] at hit
    rw [localPlan unq mem hit]
    exact analyze _ _
  | single found =>
    cases identical unq mem found eq
    exact analyze _ _
  | observed name_ inputs exits wide =>
    rw [←eq,candidate unq mem live]
    exact observe _ _ _ _ _

theorem program (unq : Unique g) (mem : q ∈ g.procs) (ordinary : q.decl.nativeLeaf.isNone) :
    Valid (contextOf q (seeds q.decl.name)) ((BitDemand.program g root seeds).getD q.decl.name {}) := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : (BitDemand.program g root seeds)[q.decl.name]? with
  | none => exact vacant
  | some plan => exact issued (BitDemand.issued h) unq mem rfl ordinary

end ViveProofs.Optimization.WordFacts.Feedback
