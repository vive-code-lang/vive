-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Workers.Agreement
import Vive.Core.Reference.Library.TaskGroup.Recovery.Journal

/-! A checked task lane consumes a suffix of its input queue. Each
    callback's result occupies its original job index, including the
    failing result that requests cancellation in a serial run. -/
