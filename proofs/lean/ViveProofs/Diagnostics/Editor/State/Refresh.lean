-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Editor.State.Project
import ViveProofs.Diagnostics.Editor.State.Reader
import ViveProofs.Diagnostics.Editor.State.Current

/-! Revalidation retains every open buffer, including on a compiler rejection. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

namespace State
open Vive.Editor

open Returned
local instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EStateM IO.Error IO.RealWorld))

theorem validation (run : Returned (validate doc tab s) u idx v) : idx.doc = doc := by
  unfold validate at run
  simp only [bind_pure,proceed] at run
  rcases caught run with run | ⟨_,_,run⟩
  · split at run
    · rename_i i loaded
      cases (given.mp run).1
      obtain ⟨p,_,loaded⟩ := Option.bind_eq_some.mp loaded
      exact projected loaded
    · split at run
      · obtain ⟨graph,t,_,run⟩ := then_.mp run
        split at run
        · exact State.surface run
        · exact State.physical run
      · exact State.physical run
  · cases (given.mp run).1; rfl

theorem refreshed (run : Returned (s.refresh out changed) u next v) : current next = current s := by
  unfold Server.refresh at run
  obtain ⟨p,t,_,run⟩ := then_.mp run
  obtain ⟨⟨pub,mid⟩,w,updates,run⟩ := then_.mp run
  obtain ⟨issues,_,_,run⟩ := then_.mp run
  obtain ⟨_,_,_,run⟩ := then_.mp run
  cases (given.mp run).1
  change current mid = current s
  rw [Std.HashMap.forIn_eq_forIn_toList] at updates
  refine loop_mem updates (fun pair => current pair.snd = current s) rfl ?_
  rintro ⟨key,f⟩ mem ⟨uris,prev⟩ _ _ _ same step
  have initial := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem
  simp only [proceed] at step
  split at step
  · obtain ⟨idx,_,valid,step⟩ := then_.mp step
    obtain ⟨diag,_,_,step⟩ := then_.mp step
    cases (given.mp step).1
    apply retain same initial
    simp only [buffer,validation valid]
  · cases (given.mp step).1
    exact same


end State

end ViveProofs.Diagnostics.Editor
