-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive.Execution

/-! Generate the equations once for proofs that unfold the primitive interpreter.
    Executable clients import `Primitive.Execution` directly. -/
namespace Vive.Core.Reference

attribute [local simp] scalarResult runOp

end Vive.Core.Reference
