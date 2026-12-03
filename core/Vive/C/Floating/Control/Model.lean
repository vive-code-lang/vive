-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-!
# Thread-control admission instructions in the strict IEEE runtime

A target chooses one active definition of the admission helper.
The RISC-V floating-register width macro can be absent. Each
gate describes the register reads and mask comparisons in the
selected function. The x86 gate tests MXCSR followed by the x87
control word. The ARM gate masks FPCR, and RISC-V tests frm. The
caller supplies the observed control-register values.
-/

namespace Vive.C.Floating.Control

inductive Target where
  | x86
  | arm
  | riscv (flen : Option Nat)
  | other
  deriving Repr, DecidableEq

def Target.defines : Target → List (String × String)
  | .x86 => [("__x86_64__", "1")]
  | .arm => [("__aarch64__", "1")]
  | .riscv flen => ("__riscv", "1") :: (flen.toList.map fun n => ("__riscv_flen", toString n))
  | .other => []

structure Registers where
  mxcsr : UInt32 := 0
  cw : UInt16 := 0
  fpcr : UInt64 := 0
  frm : UInt32 := 0
  deriving Repr

inductive Gate where
  | x86 (mxMask mxExpect cwMask cwExpect : Nat)
  | arm (mask : Nat)
  | riscv (value : Nat)
  | refuse
  deriving Repr, DecidableEq

def Gate.test (g : Gate) (r : Registers) : Bool :=
  match g with
  | .x86 a b x y => (r.mxcsr.toNat &&& a) == b && (r.cw.toNat &&& x) == y
  | .arm mask => (r.fpcr.toNat &&& mask) == 0
  | .riscv value => r.frm.toNat == value
  | .refuse => false

def expected : Target → Gate
  | .x86 => .x86 0xffc0 0x1f80 0x0c3f 0x003f
  | .arm => .arm 0x1c09f03
  | .riscv width => if 64 ≤ width.getD 0 then .riscv 0 else .refuse
  | .other => .refuse

end Vive.C.Floating.Control
