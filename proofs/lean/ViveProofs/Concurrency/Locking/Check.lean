-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External
import Vive.Core.Reference.Interleaving.WorkerService.Locks

/-! The recursive lock analysis used by the compiler's service reader. -/
namespace ViveProofs.Concurrency.Locking
export Vive.Core.Reference.Interleaving.WorkerService.Locks (Fact Table Point Kind kind native continuations target call fork instruction infer reach closed Certificate)
namespace Kind
export Vive.Core.Reference.Interleaving.WorkerService.Locks.Kind (acquire release immediate allowed after)
end Kind
namespace Fact
export Vive.Core.Reference.Interleaving.WorkerService.Locks.Fact (worker site returns)
end Fact
abbrev check (p : Vive.Core.Checked) (name : String) : Vive.Core.Result (Certificate p name) :=
  Vive.Core.Reference.Interleaving.WorkerService.Locks.check p name
end ViveProofs.Concurrency.Locking
