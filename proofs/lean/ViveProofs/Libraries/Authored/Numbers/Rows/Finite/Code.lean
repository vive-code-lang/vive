-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Guard
import ViveProofs.Libraries.Authored.Numbers.Rows.Finite.Words

namespace ViveProofs.Libraries.Authored.Numbers.Rows.Finite
open Vive.Core Reference Reference.Library

def code : List Instr := checks .narrow 37 ++ [
  .step (.scalar 8 (.integer setMax (.lit 0) (.lit 0))) 9 9,
  .step (.len 9 1) 10 10, .step (.bin .shr 9 (.reg 9) (.lit 2)) 11 11,
  .step (.set 11 (.lit 0)) 12 12, .step (.cmp .lt (.reg 11) (.reg 9)) 13 33,
  .step (.set 10 (.reg 11)) 14 14, .step (.bin .mul 13 (.reg 11) (.lit 4)) 15 15,
  .step (.byteLoad 12 1 (.reg 13) .u32le) 16 37, .step (.bin .band 15 (.reg 12) (.lit 0x7fffffff)) 17 17,
  .step (.scalar 14 (.integer cast (.reg 15) (.lit 0))) 18 37,
  .step (.scalar 16 (.integer lt (.reg 8) (.reg 14))) 19 19, .step (.scalar 17 (.wordOfBool 16)) 20 20,
  .step (.cmp .eq (.reg 17) (.lit 1)) 21 22, .step (.scalar 8 (.integer setMax (.reg 14) (.lit 0))) 22 22,
  .step (.bin .band 20 (.reg 12) (.lit 0x10000)) 23 23, .step (.bin .shr 18 (.reg 20) (.lit 16)) 24 24,
  .step (.bin .add 21 (.reg 12) (.lit 0x7fff)) 25 25, .step (.bin .add 22 (.reg 21) (.reg 18)) 26 26,
  .step (.bin .band 19 (.reg 22) (.lit 0xffffffff)) 27 27, .step (.cmp .le (.reg 11) (.lit 0x7fffffffffffffff)) 28 37,
  .step (.bin .mul 23 (.reg 11) (.lit 2)) 29 29, .step (.bin .shr 24 (.reg 19) (.lit 16)) 30 30,
  .step (.byteStore 0 (.reg 23) (.reg 24) .u16le) 31 37, .step (.bin .add 11 (.reg 11) (.lit 1)) 32 32, .jump 12,
  .step (.scalar 25 (.integer lt (.reg 8) (.lit limit.toUInt64))) 34 34, .step (.scalar 26 (.wordOfBool 25)) 35 35,
  .step (.cmp .eq (.reg 26) (.lit 1)) 36 37, .ret true, .ret false]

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
    r.s .narrow, r.two .narrow, val peak, r.n .narrow,
    field 13 Nat.toUInt64, val i, field 15 bits, field 14 (fun j => (j*4).toUInt64),
    field 17 m, field 16 m, field 18 larger, field 19 larger,
    field 23 (fun j => odd (bits j)), field 26 (fun j => biased (bits j)),
    field 22 (fun j => bits j &&& 0x10000), field 24 (fun j => bits j + 0x7fff),
    field 25 (fun j => bits j + 0x7fff + odd (bits j)), field 28 (fun j => (j*2).toUInt64),
    field 29 (value r), none, none].toArray
def state (r : Windows) (i : Nat) (prev : Option Nat) (pc : Nat) :=
  slots r i prev pc (largest r (if pc < 22 then i else i+1))

end ViveProofs.Libraries.Authored.Numbers.Rows.Finite
