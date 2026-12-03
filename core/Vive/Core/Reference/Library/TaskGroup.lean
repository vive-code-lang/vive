-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Group.Lifetime
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Settlement

/-! Checked source-library task groups. A successful serial call
    returns the unstarted job prefix and the tagged callback results
    at the corresponding suffix indices. Refusal preserves its jobs,
    token and held resources. The hosted dispatcher projects
    to interleaved lanes with individual guard, reservation
    and handle transfers. -/
