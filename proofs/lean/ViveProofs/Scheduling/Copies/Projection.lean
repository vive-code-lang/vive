-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Running
import ViveProofs.Scheduling.Fault.Frame
import ViveProofs.Scheduling.Relabel

namespace ViveProofs.Scheduling.Copies
open Vive.Core Reference

structure Projection (copies original : Checked) extends Relabel where
  find : ∀ {n q}, copies.findProc? n = some q → original.findProc? (name n) = some (proc q)
  code : ∀ q ∈ copies.procs, ∀ pc : Nat, (proc q).code[pc]? = q.code[pc]?.map (redirect name)

namespace Projection
variable (b : Projection copies original)

theorem resolves (found : Machine.findProc copies n = .ok q) : Machine.findProc original (b.name n) = .ok (b.proc q) := by
  have loc : copies.findProc? n = some q := by rw [Checked.findProc?_eq]; exact Interleaving.procedure found
  unfold Machine.findProc; rw [b.find loc]

theorem fetched {pc : Nat} (h : q ∈ copies.procs) : (b.proc q).code[pc]! = redirect b.name q.code[pc]! := by
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,b.code q h]
  cases q.code[pc]? <;> rfl

end Projection

end ViveProofs.Scheduling.Copies
