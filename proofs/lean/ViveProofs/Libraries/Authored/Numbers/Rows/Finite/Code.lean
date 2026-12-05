-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Guard
import ViveProofs.Libraries.Authored.Numbers.Rows.Finite.Words

namespace ViveProofs.Libraries.Authored.Numbers.Rows.Finite
open Vive.Core Reference Reference.Library

def code : List Instr := checks .narrow 38 ++ [
  .step (.scalar 8 (.integer setMax (.lit 0) (.lit 0))) 9 9,
  .step (.len 10 1) 10 10, .step (.divmod 9 11 (.reg 10) (.lit 4)) 11 38,
  .step (.set 13 (.lit 0)) 12 12, .step (.cmp .lt (.reg 13) (.reg 9)) 13 34,
  .step (.set 12 (.reg 13)) 14 14, .step (.bin .mulHi 16 (.reg 13) (.lit 4)) 15 15,
  .step (.cmp .eq (.reg 16) (.lit 0)) 16 38, .step (.bin .mul 15 (.reg 13) (.lit 4)) 17 17,
  .step (.byteLoad 14 1 (.reg 15) .u32le) 18 38, .step (.bin .band 18 (.reg 14) (.lit 0x7fffffff)) 19 19,
  .step (.scalar 17 (.integer cast (.reg 18) (.lit 0))) 20 38,
  .step (.scalar 19 (.integer lt (.reg 8) (.reg 17))) 21 21, .step (.scalar 20 (.wordOfBool 19)) 22 22,
  .step (.cmp .eq (.reg 20) (.lit 1)) 23 24, .step (.scalar 8 (.integer setMax (.reg 17) (.lit 0))) 24 24,
  .step (.bin .band 22 (.reg 14) (.lit 0x10000)) 25 25, .step (.bin .shr 21 (.reg 22) (.lit 16)) 26 26,
  .step (.bin .add 24 (.reg 14) (.lit 0x7fff)) 27 27, .step (.bin .add 25 (.reg 24) (.reg 21)) 28 28,
  .step (.bin .band 23 (.reg 25) (.lit 0xffffffff)) 29 29, .step (.bin .shl 26 (.reg 13) (.lit 1)) 30 30,
  .step (.bin .shr 27 (.reg 23) (.lit 16)) 31 31, .step (.byteStore 0 (.reg 26) (.reg 27) .u16le) 32 38,
  .step (.bin .add 13 (.reg 13) (.lit 1)) 33 33, .jump 12,
  .step (.scalar 28 (.integer lt (.reg 8) (.lit limit.toUInt64))) 35 35, .step (.scalar 29 (.wordOfBool 28)) 36 36,
  .step (.cmp .eq (.reg 29) (.lit 1)) 37 38, .ret true, .ret false]

def flag (a b : Nat) : UInt64 := if a < b then 1 else 0
theorem test_flag (a b : Nat) : (flag a b == 1) = decide (a < b) := by
  by_cases h : a < b <;> simp [flag,h]

/-- At each program counter a scratch slot holds the current field if its
    instruction has run, and the previous field (initially vacant) otherwise. -/
def slots (r : Windows) (i : Nat) (prev : Option Nat) (pc peak : Nat) : Slots :=
  let bits := r.number .narrow
  let field := fun (at_ : Nat) (v : Nat → UInt64) =>
    if at_ < pc then word (v i) else prev.map (fun j => .word (v j))
  let larger := fun j => flag (largest r j) (mag r j)
  let m := fun j => (mag r j).toUInt64
  [Bytes.view r.dst, Bytes.view r.src, r.n .narrow, r.w .narrow, r.w .narrow, r.rem .narrow,
    r.s .narrow, r.two .narrow, val peak, r.n .narrow, r.w .narrow, word (r.src.length.toUInt64 % 4),
    field 13 Nat.toUInt64, val i, field 17 bits, field 16 (fun j => (j*4).toUInt64), field 14 (fun _ => 0),
    field 19 m, field 18 m, field 20 larger, field 21 larger,
    field 25 (fun j => odd (bits j)), field 24 (fun j => bits j &&& 0x10000),
    field 28 (fun j => biased (bits j)), field 26 (fun j => bits j + 0x7fff),
    field 27 (fun j => bits j + 0x7fff + odd (bits j)), field 29 (fun j => (j*2).toUInt64),
    field 30 (value r), none, none].toArray
def state (r : Windows) (i : Nat) (prev : Option Nat) (pc : Nat) :=
  slots r i prev pc (largest r (if pc < 24 then i else i+1))

end ViveProofs.Libraries.Authored.Numbers.Rows.Finite
