-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

namespace ViveProofs

/-- Discard the continuation when the current operation refuses. -/
theorem refused_bind (f : α → Except ε β) (err : ε) : (throw err >>= f) = .error err := rfl

/-- A successful sequence of fallible operations has a successful intermediate result. -/
theorem except_bind_ok_iff {action : Except ε α} {next : α → Except ε β} :
    (action >>= next) = .ok out ↔ ∃ x, action = .ok x ∧ next x = .ok out := by
  cases action <;> simp [bind, Except.bind]

end ViveProofs
