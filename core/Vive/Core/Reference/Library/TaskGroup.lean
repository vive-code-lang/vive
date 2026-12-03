-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Lifetime
import Vive.Core.Reference.Library.TaskGroup.Checksum.Execute
import Vive.Core.Reference.Library.TaskGroup.Preserving.Linked

/-! Checked source-library task groups. A successful serial call
    returns the unstarted job prefix and the tagged callback results
    at the corresponding suffix indices. Refusal preserves its jobs,
    token and held resources. The hosted group
    retains the prefix and per-index callback guarantees for
    all completed interleavings. At most one previously
    authorized reservation can follow a cancellation signal. -/
