-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Motion.Safety
import ViveProofs.Renderer.Motion.Wrapped

/-! Translation validation for target profiles with loop-invariant
    calculations. `Profiles.Driver.cost` compares the two block budgets,
    `linked_iff` compares runs with a relational host, and the
    source proofs transfer the observations to either physical graph. -/
