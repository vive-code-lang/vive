-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Observe.Denied

/-! S-TASK-002. The physical continuation receives the completed
    worker group, propagates refusal or publishes the canonical
    launch error. The error representation is computed by the
    independent ValueABI codec for the declared parent Result. -/
