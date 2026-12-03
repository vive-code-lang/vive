-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Text.Cursor

/-! The natural-number token in the physical Core grammar. Its spelling
    is a nonempty sequence of ASCII decimal digits and can include
    leading zeros. The value accumulates in the natural numbers. -/
namespace ViveProofs.Text

def Digit (c : Char) := '0' ≤ c ∧ c ≤ '9'
def decimalStep (acc : Nat) (c : Char) := acc * 10 + (c.toNat - '0'.toNat)

structure Natural (text : String) (n : Nat) : Prop where
  present : text.toList ≠ []
  digits : ∀ c ∈ text.toList, Digit c
  value : text.toList.foldl decimalStep 0 = n

private theorem digit_iff (c : Char) : c.isDigit ↔ Digit c := by
  simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem isNat_iff (s : String) : s.isNat ↔ s.toList ≠ [] ∧ ∀ c ∈ s.toList, Digit c := by
  have all := Suffix.all (i := 0) (Suffix.start s) Char.isDigit
  simp only [String.isNat,Bool.and_eq_true,Bool.not_eq_true',filled,String.all,String.any,all,digit_iff]

theorem toNat_iff (s : String) : s.toNat? = some n ↔ Natural s n := by
  have value : String.foldl decimalStep 0 s = s.toList.foldl decimalStep 0 :=
    Suffix.foldl (i := 0) (Suffix.start s) _ _
  change (if s.isNat then some (String.foldl decimalStep 0 s) else none) = some n ↔ _
  rw [value]
  constructor
  · split
    · rename_i ok
      obtain ⟨present,digits⟩ := (isNat_iff s).mp ok
      exact fun e => ⟨present,digits,Option.some.inj e⟩
    · simp
  · intro h
    rw [if_pos ((isNat_iff s).mpr ⟨h.present,h.digits⟩),h.value]

theorem Natural.unique (a : Natural text n) (b : Natural text m) : n = m := a.value.symm.trans b.value

end ViveProofs.Text
