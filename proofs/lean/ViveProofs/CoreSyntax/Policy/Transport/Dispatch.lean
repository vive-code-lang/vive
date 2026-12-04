-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result.Lists
import ViveProofs.Diagnostics.Dispatch
import ViveProofs.CoreSyntax.Dispatch.Rows

/-! An ordinary instruction retains its position and its full
    contents when other rows expand into indexed dispatch arms. -/
namespace ViveProofs.CoreSyntax.Dispatch
open Vive.Core
open Diagnostics.Dispatch (Plan)

private theorem entry (run : Diagnostics.Dispatch.read scope p pc = .ok plan)
    (plain : ¬Indexed plan.source.words) : plan.entry = plan.source := by
  unfold Diagnostics.Dispatch.read at run
  obtain ⟨blocks,ok,result⟩ := Result.bind_ok run
  cases Except.ok.inj result
  change ¬Indexed p.body[pc]!.words at plain
  rw [skipped plain] at ok
  cases Except.ok.inj ok
  rfl

theorem kept {pc : Nat} (ok : Check.dispatch scope p = .ok out) (site : p.body[pc]? = some ln)
    (plain : ¬Indexed ln.words) : out.body[pc]? = some ln := by
  obtain ⟨plans,read,_,rows,emitted⟩ := Diagnostics.Dispatch.layout ok
  rw [←Array.getElem?_toList,←rows,List.getElem?_map] at site
  obtain ⟨plan,at_,rfl⟩ := Option.map_eq_some'.mp site
  obtain ⟨_,_,seen⟩ := Result.mapM_produced read (List.mem_of_getElem? at_)
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  rw [←Array.getElem?_toList,emitted,List.getElem?_append_left (by simpa using inside),List.getElem?_map,at_]
  simp [entry seen plain]

end ViveProofs.CoreSyntax.Dispatch
