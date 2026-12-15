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
    (site : f.proc.code[f.pc]? = some ins) : allowed kind ins := by
  have here := active code (policy_closed checked) source ok path
  have cap := (Array.getElem?_eq_some_iff.mp site).1
  exact CallPolicy.allows_site (code _ here.member (by omega)) here.visited site (checked _ here.member here.accepted).1

theorem ordinary_exit {r : CallRestrictions} (code : LocalCode p)
    (checked : r.Closed kind p.procs) (source : p.findProc? root = some q) (ok : allows r root)
    (run : Execution p policy oracle (Machine.frame q args) [] m h stop mem k) :
    ∃ ok out, stop = .returned ok out := by
  cases stop with
  | returned ok out => exact ⟨ok,out,rfl⟩
  | fault why =>
    obtain ⟨f,_,_,_,path,site⟩ := run.fault_site
    exact False.elim (instruction code checked source ok path site)

end Vive.Core.Reference.Provider.Calls

