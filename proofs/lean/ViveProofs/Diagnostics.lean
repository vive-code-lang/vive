-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Host

/-!
# VC-018. Where did a fault occur?

`Diagnostics.certify files root` loads the captured declarations and checks
the graph used by the Reference host, including its private symbols.
`Report.hostFault` starts with a fault in the public serial report. It finds the active
worker and the chain of suspended callers, the original definition and the
precise line containing the authored `fault` or `fault()`. The declaration reader and
the captured text both identify the operation there. This certificate
applies when all reached faults have an explicit source instruction.

`Diagnostics.check` extends a whole-program translation with a location
check at corresponding fault PCs. `Certificate.execution_iff` preserves
the exact ordinary return or fault diagnostic, final memory and provider
state in both directions. It also applies to generated faults when the
expanded and selected locations agree.
-/
