-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Natural
import ViveProofs.Grammar.ByteLiterals

namespace ViveProofs.Codes.CHeader

open Grammar.ByteLiterals (Nibble hex_iff)

inductive Digits : List Char → Nat → Nat → Prop
  | done : Digits [] n n
  | next (digit : Nibble c k) (rest : Digits cs (16*n+k) v) : Digits (c::cs) n v

def digits? : List Char → Nat → Option Nat
  | [],n => some n
  | c::cs,n => (Vive.Core.ByteLiterals.hex c).bind fun k => digits? cs (16*n+k)

theorem digits_iff : digits? cs n = some val ↔ Digits cs n val := by
  induction cs generalizing n with
  | nil =>
    simp only [digits?,Option.some.injEq]
    exact ⟨fun e => e ▸ .done, fun h => by cases h; rfl⟩
  | cons c cs ih =>
    simp only [digits?,Option.bind_eq_some,hex_iff,ih]
    exact ⟨fun ⟨_,digit,tail⟩ => .next digit tail, fun h => by cases h; exact ⟨_,by assumption,by assumption⟩⟩

/-- An unsuffixed integer in the generated header. A decimal value
    fits a signed 64-bit C type. A hexadecimal value fits an unsigned
    64-bit type. The decimal spelling excludes ambiguous octal forms. -/
def Integer (src : List Char) (value : Nat) :=
  match src with
  | '0'::'x'::xs => xs ≠ [] ∧ Digits xs 0 value ∧ value < 2^64
  | _ => (src.head? = some '0' → src = ['0']) ∧ Text.Natural (String.mk src) value ∧ value < 2^63

def integer? (src : List Char) : Option Nat :=
  match src with
  | '0'::'x'::xs => do
    guard (xs ≠ [])
    let n ← digits? xs 0
    guard (n < 2^64)
    return n
  | _ => do
    guard (src.head? ≠ some '0' ∨ src = ['0'])
    let n ← (String.mk src).toNat?
    guard (n < 2^63)
    return n

theorem integer_iff : integer? src = some val ↔ Integer src val := by
  unfold integer? Integer
  split <;> simp [Option.bind_eq_some,guard,digits_iff,Text.toNat_iff]

end ViveProofs.Codes.CHeader
