-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Claim.Certificate
import Vive.Core.Reference.Library.TaskGroup.Lane.Spec

/-! The compiled task-library helpers. `Claim.Certificate.returns`
    identifies the last job and its result reservation. The task
    lane's one-pass dialogue exposes the selected callbacks through
    its final unlock or its publication and return to the loop. -/
