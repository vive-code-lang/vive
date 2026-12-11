-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Runnable.Operands
import Vive.Core.Reference.Interleaving.Authority.Plan
import Vive.Core.Reference.Scheduler.Execution

/-! Entry grants, initial scheduler state and evidence required for progress. -/
namespace Vive.Core.Reference.Interleaving.Runnable

def grants (q : CheckedProc) := Runtime.Service.Grants.ofEntry q.decl.capabilities.entry.model

def boot (q : CheckedProc) (args : Slots) (mem : Memory) := Scheduler.boot q args (grants q) mem 17

theorem resolved_mem {p : Checked} (resolved : p.findProc? name = some q) : q ∈ p.procs :=
  List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ resolved)

structure Certificate (src : Program) (p : Checked) (q : CheckedProc) (names : List String) where
  operands : Plan src p names
  authority : Authority.Plan p
  member : q ∈ p.procs
  fresh : q.decl.capabilities.entry.model = (grants q).entry

def certify (src : Program) (p : Checked) (name : String) (q : CheckedProc) (names : List String)
    (resolved : p.findProc? name = some q) (auth : Authority.Plan p) : Certification.Result (Certificate src p q names) := do
  let operands ← check src p names
  if fresh : q.decl.capabilities.entry.model == (grants q).entry then
    return ⟨operands.down,auth,resolved_mem resolved,eq_of_beq fresh⟩
  throw ⟨name,none,"entry requires protocol grants in an intermediate state"⟩

end Vive.Core.Reference.Interleaving.Runnable
