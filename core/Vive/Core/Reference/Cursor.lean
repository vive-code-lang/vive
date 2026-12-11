-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operands

namespace Vive.Core.Reference

/-- The cursor read and the live slot name the same capacity and compaction state. -/
theorem readCompact_iff : readCompact s i = .ok (cap,state) ↔ liveAt s i = .ok (.compact cap state) := by
  constructor
  · intro read
    obtain ⟨v,live,cursor⟩ := Result.bind_ok read
    cases v <;> try contradiction
    cases cursor
    exact live
  · intro live
    unfold readCompact
    rw [live]
    rfl

end Vive.Core.Reference
