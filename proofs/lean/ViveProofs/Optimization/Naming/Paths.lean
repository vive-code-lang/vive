-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Builder
import Vive.Core.Instantiation.ReachProof

/-! The builder records effects exactly at visited instructions in the frame. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
private def children (code : Array Vive.Core.Instr) (pc : Nat) :=
  (Vive.Core.Instr.successors code[pc]!).filter (· < code.size)

private abbrev Route (code : Array Vive.Core.Instr) := Vive.ControlFlow.Path (children code)

private theorem valid (pos : 0 < code.size) (path : Route code pc) : pc < code.size := by
  cases path with
  | root here => cases List.mem_singleton.mp here; exact pos
  | step _ nxt mem =>
    cases Except.ok.inj nxt
    exact of_decide_eq_true (List.mem_filter.mp mem).2

private theorem visit (pos : 0 < code.size) (path : Route code pc) : ProcFlow.Visited code pc := by
  induction path with
  | root here => cases List.mem_singleton.mp here; exact .entry
  | @step k _ _ previous nxt mem ih =>
    cases Except.ok.inj nxt
    have h := valid pos previous
    exact ih.edge (getElem?_pos code k h) (by simpa [getElem!_pos code k h] using (List.mem_filter.mp mem).1)

private theorem route (path : ProcFlow.Visited code pc) (bound : pc < code.size) : Route code pc := by
  induction path with
  | entry => exact .entry
  | @edge k _ _ _ found mem ih =>
    obtain ⟨h,rfl⟩ := Array.getElem?_eq_some_iff.mp found
    exact (ih h).follow (by simp [children,getElem!_pos code k h,mem,bound])

theorem active_iff (nonempty : 0 < code.size) :
    (active code)[(pc : Nat)]? = some true ↔ pc < code.size ∧ ProcFlow.Visited code pc := by
  have run : (Vive.ControlFlow.reachable code.size (children code)).isOk :=
    Vive.ControlFlow.reachable_iff.mpr (fun _ p => valid nonempty p)
  cases h : Vive.ControlFlow.reachable code.size (children code) with
  | error k => rw [h] at run; contradiction
  | ok bits =>
    change ((Vive.ControlFlow.reachable code.size (children code)).toOption.get!)[pc]? = some true ↔ _
    rw [h]
    exact ((Vive.ControlFlow.reachable_exact h).marked pc).trans
      ⟨fun p => ⟨valid nonempty p,visit nonempty p⟩,fun h => route h.2 h.1⟩

end ViveProofs.Optimization.Naming
