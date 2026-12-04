-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.UTF8.Characters.Spelling

/-! A supplementary scalar has one high and one low surrogate.
    Recombining their ten-bit digits recovers its exact value. -/
namespace Vive.Core.Reference.Library.UTF16

def high (n : Nat) := 0xd800+(n-0x10000)/1024
def low (n : Nat) := 0xdc00+(n-0x10000)%1024
def initial (n : Nat) := if n<65536 then n else high n
def pending (n : Nat) := if n<65536 then 0 else low n
def held (n : Nat) := if n=0 then [] else [n]
def encode (n : Nat) := initial n :: held (pending n)
def leading (h : Nat) := 55296≤h ∧ h<56320
def trailing (l : Nat) := 56320≤l ∧ l<57344
def combine (a b : Nat) := 65536+(a-55296)*1024+(b-56320)
theorem digits (valid : UTF8.unicode n) (wide : 65536≤n) :
    leading (high n) ∧ trailing (low n) ∧ combine (high n) (low n)=n := by
  have := valid.1
  unfold leading trailing combine high low; omega
theorem tail (n) : pending n=0 ∨ trailing (pending n) := by
  unfold pending; split
  · exact .inl rfl
  · right; unfold trailing low; omega
theorem bounded (v : UTF8.unicode n) : initial n<65536 := by
  unfold initial; split
  · assumption
  · have h := (digits v (by omega)).1.2; omega
theorem single (h : n<65536) : encode n=[n] := by simp [encode,initial,pending,held,h]
theorem pair (h : 65536≤n) : encode n=[high n,low n] := by
  have := Nat.not_lt.mpr h
  simp [encode,initial,pending,held,this,low]
theorem sizes {a : UTF8.Characters.Letter} (s : a.valid f) :
    (encode a.code).length≤a.width ∧ a.width≤3*(encode a.code).length := by
  have b := s.size
  have min := s.scalar.unicode.2
  rw [←s.point,←s.width] at min
  by_cases lt : a.code<65536
  · have top : a.width≤3 := by
      by_cases eq : a.width=4
      · simp [UTF8.minValue,eq] at min; omega
      · omega
    rw [single lt]; simp; omega
  · have high : 2≤a.width := by
      by_cases one : a.width=1
      · have h : UTF8.head (UTF8.next f a.base)<128 := by
          rw [s.width,UTF8.size,UTF8.width] at one
          split at one
          · assumption
          · split at one <;> first | contradiction | split at one <;> contradiction
        have small : a.code<128 := by rw [s.point,UTF8.codePoint,UTF8.number,if_pos h]; exact h
        omega
      · omega
    rw [pair (Nat.le_of_not_gt lt)]; simp; omega
def units (xs : List UTF8.Characters.Letter) := xs.flatMap fun x => encode x.code
theorem extent (h : UTF8.Characters.Spells f i j xs) :
    (units xs).length≤j-i ∧ j-i≤3*(units xs).length := by
  induction h with
  | empty => simp [units]
  | more a s r ih =>
    have := sizes s
    have := r.le
    change (encode a.code++units _).length≤_ ∧ _≤3*(encode a.code++units _).length
    rw [List.length_append]
    unfold UTF8.Characters.Letter.end_ at *
    omega

end Vive.Core.Reference.Library.UTF16
