-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

/-- The external result slot publishes a Boolean as the word 0 or 1. -/
def Vive.Core.Ty.hostResultCarrier (ty : Ty) : Ty :=
  if ty == .boolean then .word else ty
