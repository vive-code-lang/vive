-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Reply.Source
import Vive.Compiler.Correspondence.Tasks.Reply.Denied

/-! S-TASK-002. From the checked scope, read the ordered result slots
    of its child and foreground calls. Each nested dispatch carries a
    status and the groups of returned fields. The result certificate
    follows every ordinary join edge and the unstarted edge through
    the actual dispatcher and the return from its window call. -/
