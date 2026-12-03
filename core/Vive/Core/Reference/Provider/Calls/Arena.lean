-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Calls.Check
import Vive.Core.Reference.FrameOccupancy.Arena.Other

/-! When the selected call closure contains no destination operations,
    an ordinary returning invocation preserves every reservation
    and the source of fresh arena identities. -/
namespace Vive.Core.Reference.Provider.Calls

open Ownership.Arena (Unchanged)

private def destination : Instr → Bool
  | .step (.destination _) .. => true
  | _ => false

def avoidsArenas (p : Checked) (r : CallRestrictions) :=
  p.procs.all fun q => r.blocked.contains q.decl.name || q.code.toList.all (fun i => !destination i)

private theorem regular (h : avoidsArenas p r) (a : Active p (allows r) q pc)
    (site : q.code[pc]? = some (.step op y n)) : ∀ t, op ≠ .destination t := by
  intro t eq
  have ok := List.all_eq_true.mp h q a.member
  have outside : r.blocked.contains q.decl.name = false := by
    simpa [allows,Std.HashSet.mem_iff_contains] using a.accepted
  simp only [outside,Bool.false_or] at ok
  have hit := List.all_eq_true.mp ok _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? site))
  simp [eq,destination] at hit

private theorem next_ (h : avoidsArenas p r) (a : Active p (allows r) f.proc f.pc)
    (step : Step p policy closed f stack m host (.next g ks mem) k) : Unchanged m mem := by
  cases step with
  | foreign req => cases req; contradiction
  | ordinary raw =>
    cases stack <;> cases InstructionStep.observed raw <;> try exact ⟨rfl,rfl⟩
    all_goals apply Ownership.Arena.ordinary (regular h a (by assumption)); assumption

theorem Selection.arenas {s : Selection p root kind} (found : p.findProc? root = some q)
    (safe : avoidsArenas p s.restrictions)
    (run : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (.returned ok slots,mem)) :
    Unchanged m mem := by
  have go : ∀ {f stack n k}, Prefix p policy Provider.closed q args m () f stack n k → Unchanged m n := by
    intro f stack n k path
    induction path with
    | begin => exact ⟨rfl,rfl⟩
    | next prior step ih =>
      have effect := next_ safe (s.prefix_ found prior).1 step
      exact ⟨effect.1.trans ih.1,effect.2.trans ih.2⟩
  obtain ⟨_,stack,_,_,path,step⟩ := (Execution.of_exec (oracle := Provider.closed) (host := ()) run).terminal .begin
  cases step with
  | foreign req => cases req
  | ordinary raw => cases stack <;> cases InstructionStep.observed raw; exact go path

end Vive.Core.Reference.Provider.Calls
