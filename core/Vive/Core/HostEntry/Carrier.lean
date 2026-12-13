-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations

/-- Implementations can use local slot names. Host labels belong to the public header. -/
def Vive.Core.Proc.hostLabel (d : Proc) : String → String :=
  if d.sourceSlots.isEmpty then id else
    let names := Std.HashMap.ofList d.sourceSlots
    fun n => names.getD n n

/-- An edit lends the inline value's place to the worker on both exits. -/
def Vive.Core.Slot.hostEdit (s : Slot) : Bool :=
  s.methodMode == .edit && (s.ty.isScalar || s.ty matches .named .. | .array ..)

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
