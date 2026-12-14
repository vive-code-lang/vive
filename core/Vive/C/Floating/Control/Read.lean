-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Floating.Control.Registers

/-!
# Inspecting the actual admission predicate

The helper's complete return expression identifies a register,
mask and equality test. On x86, the short-circuit condition
first reads MXCSR, then calls the no-wait x87 helper with the
parsed mask. AArch64 constructs its mask from shifted uint64
fields and unsigned constants. RISC-V compares the value read
from frm to the declared mode. The fallback returns false.

The certificate retains both supplied runtime header texts,
the selected macro profile and the recovered gate. The expected
mask comparison is the bridge to the register-field theorem.
-/

namespace Vive.C.Floating.Control

open Header (Source Profile)
open Vive.C.Read

private def unsigned : Vive.C.Read Nat := do
  let .unsigned x ← next | failure
  return x

private def piece : Vive.C.Read Nat := do
  if let some x ← optional unsigned then return x
  let a ← after "(UINT64_C(" number
  let k ← after ") <<" number
  skip ")"
  guard (k < 64)
  return (a*2^k) % 2^64

private def gate (src : Source) : Vive.C.Read Gate := do
  if ← accept "(_mm_getcsr() &" then
    let csr ← unsigned
    let value ← after ") ==" unsigned
    let cw ← after "&& vv_ieee_x87(" number
    skip ")"
    guard (cw < 2^16 && (src.includes.lookup "<xmmintrin.h>").isSome)
    return .x86 csr value cw (← liftM (readX87 src))
  if ← accept "!(vv_ieee_save() & (" then
    guard (readSave src == some .fpcr)
    let first ← piece
    let rest ← many (after "|" piece)
    skip "))"
    return .arm (rest.foldl (· ||| ·) first)
  if ← accept "vv_ieee_save() ==" then
    guard (readSave src == some .frm)
    return .riscv (← number)
  skip "false"
  return .refuse

def predicate (src : Source) : Option Gate := do
  complete (after "return" (gate src) <* skip ";") (← emptyParams src "vv_ieee_admitted" "bool")

def read (profile : Profile) (header control : String) :=
  (select profile header control).bind predicate

structure Certificate (profile : Profile) (header control : String) where
  gate : Gate
  parsed : read profile header control = some gate
  valid : gate = expected profile.target

def inspect? (profile : Profile) (header control : String) :
    Option (Certificate profile header control) := do
  let ⟨gate, parsed⟩ ← (read profile header control).attach
  if h : gate = expected profile.target then return ⟨gate, parsed, h⟩ else none

end Vive.C.Floating.Control
