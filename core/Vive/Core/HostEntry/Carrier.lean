-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

/-- The external result slot publishes a Boolean as the word 0 or 1. -/
def Vive.Core.Ty.hostResultCarrier (ty : Ty) : Ty :=
  if ty == .boolean then .word else ty

/-- C and Rust exchange complete IEEE payloads in unsigned integers. -/
def Vive.IEEE.Precision.hostRep : Precision → Vive.Core.IntRep
  | .binary32 => ⟨false,.u32⟩
  | .binary64 => ⟨false,.u64⟩

def Vive.Core.Ty.hostResultRep? (ty : Ty) : Option IntRep :=
  match ty.hostResultCarrier with
  | .fp p => some p.hostRep
  | t => t.intDomain?.map (·.rep)
