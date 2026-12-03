-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Control.Read
import ViveProofs.Exports.Floating.Control.Masks

/-!
# Exact admission conditions for a strict floating-point call

On x86-64 the MXCSR rounding mode is nearest, DAZ and FTZ are
clear, and every exception is masked in both MXCSR and the x87
control word. The x87 rounding field is also nearest. AArch64
checks its rounding mode, flush-to-zero selector, five low trap
enables, input-denormal trap enable and both low alternative
handling controls. RISC-V requires floating-register width at
least 64 and frm zero. Other targets refuse.

`control_iff` derives these conditions from the parsed gate for
every register value. On x86 the sticky exception flags are
outside the tested fields.
-/

namespace ViveProofs.Exports.Floating.Control

open Vive.C.Floating.Control (Target Registers Gate Certificate expected)

def MXCSR (x : Nat) :=
  field x 6 1 = 0 ∧ field x 7 6 = 63 ∧ field x 13 2 = 0 ∧ field x 15 1 = 0

def X87 (cw : Nat) := cw%64 = 63 ∧ field cw 10 2 = 0

def FPCR (x : Nat) :=
  field x 22 2 = 0 ∧ field x 24 1 = 0 ∧ field x 8 5 = 0 ∧ field x 15 1 = 0 ∧ x%4 = 0

def Eligible (target : Target) (r : Registers) :=
  match target with
  | .x86 => MXCSR r.mxcsr.toNat ∧ X87 r.cw.toNat
  | .arm => FPCR r.fpcr.toNat
  | .riscv flen => 64 ≤ flen.getD 0 ∧ r.frm.toNat = 0
  | .other => False

instance : Decidable (Eligible t r) := by
  cases t <;> dsimp [Eligible, MXCSR, X87, FPCR] <;> infer_instance

theorem mxcsr_iff (x : Nat) : x &&& 0xffc0 = 0x1f80 ↔ MXCSR x := by
  rw [mxcsr_bits]
  unfold MXCSR field
  omega

theorem cw_iff (x : Nat) : x &&& 0xc3f = 0x3f ↔ X87 x := by
  rw [cw_bits]
  unfold X87
  omega

theorem fpcr_iff (x : Nat) : x &&& 0x1c09f03 = 0 ↔ FPCR x := by
  rw [fpcr_bits]
  unfold FPCR field
  omega

theorem gate_iff (arch : Target) (r : Registers) : (expected arch).test r ↔ Eligible arch r := by
  cases arch with
  | x86 => simp [expected, Gate.test, Eligible, mxcsr_iff, cw_iff]
  | arm => simp [expected, Gate.test, Eligible, fpcr_iff]
  | riscv flen =>
    by_cases supported : 64 ≤ flen.getD 0 <;> simp [expected, Gate.test, Eligible, supported]
  | other => simp [expected, Gate.test, Eligible]

theorem control_iff (cert : Certificate profile header envText) (r : Registers) :
    cert.gate.test r ↔ Eligible profile.target r := by rw [cert.valid, gate_iff]

end ViveProofs.Exports.Floating.Control
