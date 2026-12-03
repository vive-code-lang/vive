-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.CallTree.Projected
import Vive.Core.Reference.Interleaving.CallTree.Caller

/-! An ordinary hosted return projects to a tree of actual prepared
    calls and a chronological stream of state changes. Each local
    call resumes with its own results. Each fork merges two complete
    invocation trees while preserving each child's event order. -/
