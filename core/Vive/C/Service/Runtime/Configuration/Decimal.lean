-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Configuration.Syntax

/-!
# Full decimal conversion into an unsigned C word

Use the C locale contract of strtoumax on a NUL-terminated
argument. The wrapper checks its first character, end pointer,
errno and UINT64_MAX. A successful full conversion is a nonempty
sequence of ASCII digits whose value fits the destination word.
-/
namespace Vive.C.Service.Runtime.Configuration

open Vive.Runtime.Service (RunOptions)

def Decimal.natural (d : Decimal) (text : String) : Option Nat :=
  if !text.isEmpty && text.all (fun c => c.val ≥ d.low && c.val ≤ d.high) then
    some (text.foldl (fun n c => d.base*n + (c.toNat - d.low.toNat)) 0)
  else none

def Decimal.parse (d : Decimal) (text : String) : Option UInt64 := do
  let n ← d.natural text
  if n < 2^64 then some n.toUInt64 else none

theorem interpreted (s : String) : Decimal.standard.natural s = s.toNat? := by
  simp only [Decimal.natural,Decimal.standard,String.toNat?,String.isNat,Char.isDigit]
  simp only [Nat.mul_comm 10]
  rfl

theorem bounded (n : Nat) (h : n < 2^64) : n.toUInt64.toNat = n := by
  simp [Nat.mod_eq_of_lt h]

theorem decimal (s : String) : (Decimal.standard.parse s).map UInt64.toNat = s.toNat?.filter (· < 2^64) := by
  simp only [Decimal.parse,interpreted]
  cases s.toNat? with
  | none => rfl
  | some n =>
    by_cases fits : n < 2^64
    · simp [fits,Option.filter,bounded n fits]
    · simp [fits,Option.filter]

end Vive.C.Service.Runtime.Configuration
