-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Calls.Policy
import Vive.Core.Reference.Provider.Terminal

/-! The instruction policy actually checked at a reached PC.
    Explicit faults require a separate exclusion proof. Shared
    observations are outside an isolated call. -/
namespace Vive.Core.Reference.Provider.Calls

abbrev allowed := CallPolicy.allowed

theorem instruction {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (path : Prefix p policy oracle q args m h f stack mem k)
    (site : f.proc.code[f.pc]? = some ins) : allowed f.proc kind ins := by
  have here := active code (policy_closed checked) source ok path
  have cap := (Array.getElem?_eq_some_iff.mp site).1
  exact CallPolicy.allows_site (code _ here.member (by omega)) here.visited site (checked _ here.member here.accepted).1

theorem excluded_fault {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (raised : Execution p policy oracle (Machine.frame q args) [] m h (.fault why) mem k) :
    ∃ body ∈ p.procs, allows r body.decl.name ∧ body.excludesExplicitFault ∧
      ∃ pc, ProcFlow.Visited body.code pc ∧ body.code[pc]? = some .fault := by
  obtain ⟨f,_,_,_,path,at_⟩ := raised.fault_site
  have here := active code (policy_closed checked) source ok path
  exact ⟨f.proc,here.member,here.accepted,instruction code checked source ok path at_,f.pc,here.visited,at_⟩

def Resolved (p : Checked) (r : CallRestrictions) :=
  ∀ q ∈ p.procs, allows r q.decl.name → q.excludesExplicitFault →
    ∀ pc, ProcFlow.Visited q.code pc → q.code[pc]? ≠ some .fault

theorem ordinary_exit {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (proof : Resolved p r)
    (run : Execution p policy oracle (Machine.frame q args) [] m h stop mem k) :
    ∃ ok out, stop = .returned ok out := by
  cases stop with
  | returned ok out => exact ⟨ok,out,rfl⟩
  | fault why =>
    obtain ⟨q,member,accepted,tag,pc,visited,site⟩ := excluded_fault code checked source ok run
    exact (proof q member accepted tag pc visited site).elim

end Vive.Core.Reference.Provider.Calls

