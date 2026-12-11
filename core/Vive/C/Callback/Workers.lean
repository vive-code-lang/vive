-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Evaluate
import Vive.C.Callback.Workers.Parser

/-! Invoke a named worker from a supplied C translation unit. -/
namespace Vive.C.Callback.Workers

def invoke (u : TranslationUnit) (h : Host UInt64 Views.Descriptor) (n : Nat) (name : String) (params : List Mode)
    (xs : Slots UInt64 Views.Descriptor) := exec (program u) h concrete n name params xs

end Vive.C.Callback.Workers
