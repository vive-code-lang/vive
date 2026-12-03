-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Calls

/-! A provider extension is relevant only at admitted leaves. Changing
    the oracle outside the static dependency closure cannot add or
    remove the completed runs of a selection. -/
namespace Vive.Core.Reference.Provider.Calls

variable {oracle other : Oracle σ}

def Supports (p : Checked) (accept : String → Prop) (oracle other : Oracle σ) :=
  ∀ q ∈ p.procs, accept q.decl.name → ∀ leaf, q.decl.nativeLeaf = some leaf →
    ∀ args mem state reply next, oracle leaf args mem state reply next → other leaf args mem state reply next

theorem Supports.step (code : LocalCode p) (cl : Closed p accept) (allow : Supports p accept oracle other)
    (atPC : Active p accept f.proc f.pc) (run : Step p policy oracle f stack m h n k) :
    Step p policy other f stack m h n k := by
  cases run with
  | ordinary ran => exact .ordinary ran
  | foreign call =>
    cases call with
    | dispatch site prepared found native used =>
      apply Step.foreign (.dispatch site prepared found native ?_)
      have hit := resolved found
      rw [← Checked.findProc?_eq] at hit
      exact allow _ (member_of hit) ((name_of hit).symm ▸ atPC.target code cl site) _ native _ _ _ _ _ used

variable (code : LocalCode p) (cl : Closed p accept) (found : p.findProc? root = some q) (start : accept root)
include code cl found start

theorem Supports.prefix_ (allow : Supports p accept oracle other) (run : Prefix p policy oracle q args m h f stack mem k) :
    Prefix p policy other q args m h f stack mem k := by
  induction run with
  | begin => exact .begin
  | next path step ih => exact .next ih (allow.step code cl (active code cl found start path) step)

private theorem continues (allow : Supports p accept oracle other) (path : Prefix p policy oracle q args m h f stack mem k)
    (run : Execution p policy oracle f stack mem k result last final) : Execution p policy other f stack mem k result last final := by
  induction run with
  | stop raw => exact .stop (allow.step code cl (active code cl found start path) raw)
  | next step _ ih => exact .next (allow.step code cl (active code cl found start path) step) (ih (.next path step))

theorem Supports.execution (allow : Supports p accept oracle other)
    (run : Execution p policy oracle (Machine.frame q args) [] m h result mem k) :
    Execution p policy other (Machine.frame q args) [] m h result mem k :=
  continues code cl found start allow .begin run

theorem unaffected (forward : Supports p accept oracle other) (backward : Supports p accept other oracle) :
    Execution p policy oracle (Machine.frame q args) [] m h result mem k ↔
      Execution p policy other (Machine.frame q args) [] m h result mem k :=
  ⟨forward.execution code cl found start,backward.execution code cl found start⟩

/-- A closed selection executes with exactly the ordinary machine
    outcomes and leaves the entire host unchanged. -/
theorem ordinary_iff (none_ : ∀ q ∈ p.procs, accept q.decl.name → q.decl.nativeLeaf = none) :
    Execution p policy oracle (Machine.frame q args) [] m h result mem k ↔
      k = h ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (result,mem) := by
  have only : Supports p accept oracle Provider.closed := by
    intro q mem accepted leaf native
    rw [none_ q mem accepted] at native
    cases native
  constructor
  · intro run; exact (only.execution code cl found start run).closed
  · rintro ⟨rfl,_,ran⟩; exact Execution.of_exec ran

end Vive.Core.Reference.Provider.Calls
