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
open Scalar (Token Tokens)

private def piece : Tokens → Option (Nat × Tokens)
  | .unsigned a :: rest => some (a, rest)
  | .symbol "(" :: .name "UINT64_C" :: .symbol "(" :: .number a :: .symbol ")" ::
      .symbol "<<" :: .number k :: .symbol ")" :: rest => do
    guard (k < 64)
    return ((a*2^k) % 2^64, rest)
  | _ => none

private def mask : Nat → Tokens → Option (Nat × Tokens)
  | 0, _ => none
  | fuel+1, ts => do
    let (part, rest) ← piece ts
    match rest with
    | .symbol "|" :: more =>
      let (tail, after_) ← mask fuel more
      return (part ||| tail, after_)
    | _ => return (part, rest)

def predicate (src : Source) : Option Gate := do
  let .name "return" :: test ← emptyParams src "vv_ieee_admitted" "bool" | none
  match test with
  | [.symbol "(", .name "_mm_getcsr", .symbol "(", .symbol ")", .symbol "&", .unsigned csr, .symbol ")",
      .symbol "==", .unsigned value, .symbol "&&", .name "vv_ieee_x87", .symbol "(", .number cw, .symbol ")", .symbol ";"] =>
    guard (cw < 2^16 && (src.includes.lookup "<xmmintrin.h>").isSome)
    return .x86 csr value cw (← readX87 src)
  | .symbol "!" :: .symbol "(" :: .name "vv_ieee_save" :: .symbol "(" :: .symbol ")" :: .symbol "&" ::
      .symbol "(" :: terms =>
    guard (readSave src == some .fpcr)
    let (value, [.symbol ")", .symbol ")", .symbol ";"]) ← mask terms.length terms | none
    return .arm value
  | [.name "vv_ieee_save", .symbol "(", .symbol ")", .symbol "==", .number value, .symbol ";"] =>
    guard (readSave src == some .frm)
    return .riscv value
  | [.name "false", .symbol ";"] => return .refuse
  | _ => none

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
