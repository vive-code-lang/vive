-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Peeling.Safety
import ViveProofs.Renderer.Peeling.Wrapped

/-! Translation validation for target profiles containing short-trip
    loop peeling. `Driver.cost` compares the two block budgets,
    `linked_iff` compares runs with a relational host, and the
    source proofs transfer the observations to either physical graph. -/
