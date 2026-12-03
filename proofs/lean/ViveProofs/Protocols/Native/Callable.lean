-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Export
import ViveProofs.Protocols.Native.Borrowed

/-! Every successful native callable whose graph requires cancellation
    protection encloses its selected worker, across all calling conventions. -/
namespace ViveProofs.Protocols.Native

open Vive.Core
open Vive.Core.Native

theorem callable_issued {entry : Vive.Core.Native.Callable}
    (prepared : Native.prepareCallable graph name symbol embedded value policy options workspace binding host = .ok entry)
    (needs : Mask.required graph) :
    ∃ q, Native.lookupProc graph name = .ok q ∧
      Enclosed (entry.lowering.toModule.symbol q.decl.name) entry.wrapper.code := by
  unfold Native.prepareCallable at prepared
  obtain ⟨q,found,prepared⟩ := Result.bind_ok prepared
  refine ⟨q,found,?_⟩
  cases binding <;> cases host <;> simp only [needs,pure_bind] at prepared
  all_goals
    repeat' first
      | obtain ⟨_,_,prepared⟩ := Result.bind_ok prepared
      | (cases Except.ok.inj prepared; exact host_issued (q := q) (by assumption))
      | (cases Except.ok.inj prepared; exact borrowed_issued (q := q) (by assumption))
      | (change Except.error _ = .ok entry at prepared; cases prepared)
      | split at prepared

end ViveProofs.Protocols.Native
