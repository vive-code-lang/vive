-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Typing.Producer.Protocol.Specialization
import ViveProofs.Cost.Grants

/-! The exact protocol receipt yields principal, executable worklist tables. -/
namespace ViveProofs.Typing.Producer.Protocol
open Vive.Core

theorem Receipt.solved (r : Receipt p) : ∃ names, Capabilities.Solved p names := by
  obtain ⟨ns,run,grants⟩ := r
  exact ⟨ns,run,fun q mem => Cost.Grants.accepted_iff.mpr (grants q mem)⟩

end ViveProofs.Typing.Producer.Protocol
