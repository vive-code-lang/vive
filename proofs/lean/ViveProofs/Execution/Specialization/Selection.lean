-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Specialization.Preparation
import ViveProofs.Execution.Specialization.Refusals
import Vive.Core.Reference.Typing.Code

/-! A concrete image reissues ordinary instructions after declaration and operand elaboration. -/
namespace ViveProofs.Execution.Specialization
open Vive.Core Check Result

open Reference

theorem reissued {o : Admission.Origin} (ok : o.Produces src mode except_ p) (source : Batch o.source.procs)
    (aliases : ∀ d ∈ o.source.procs, Aliases d) : Typed.NoKeys p := by
  intro q mem
  by_cases impl : Typing.body q
  · exact allocated ok mem (fun s frame => ready ok mem frame impl (resolver source (aliases _ s.member)))
  intro i ins hit
  exact (impl (localProc ok mem hit)).elim

end ViveProofs.Execution.Specialization
