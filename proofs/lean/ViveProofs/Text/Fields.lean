-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Wire.Decimal
import ViveProofs.Text.Natural

/-! Read a known spelling or a canonical decimal field from a source
    prefix and recover its exact unconsumed suffix. -/
namespace ViveProofs.Text.Fields

def strip (head_ src : List Char) := if head_ <+: src then some (src.drop head_.length) else none

theorem strip_iff : strip head_ src = some rest ↔ src = head_ ++ rest := by
  unfold strip
  constructor
  · split
    · rename_i h
      obtain ⟨tail,rfl⟩ := h
      rw [List.drop_left]
      exact fun same => congrArg (head_ ++ ·) (Option.some.inj same)
    · intro h; contradiction
  · rintro rfl
    rw [if_pos ⟨_,rfl⟩,List.drop_left]

@[simp] theorem strip_append (xs ys : List Char) : strip xs (xs ++ ys) = some ys := strip_iff.mpr rfl

/-- A canonical unsigned decimal number followed by one delimiter. -/
def number (stop : Char) (src : List Char) : Option (Nat × List Char) := do
  let n ← (String.mk (src.takeWhile Char.isDigit)).toNat?
  let rest ← strip ((toString n).toList ++ [stop]) src
  return (n,rest)

theorem digits_iff (n : Nat) : Wire.Numeral n chars ↔ chars = (toString n).toList :=
  (Wire.decimal_iff (.ofNat n) (String.mk chars)).trans String.ext_iff

private theorem digits (n : Nat) : Wire.Numeral n (toString n).toList :=
  (Wire.decimal_iff (.ofNat n) _).mpr rfl

theorem natural (n : Nat) : Natural (toString n) n := (toNat_iff _).mp (digits n).parse

private theorem taken (xs : List Char) (all : ∀ c ∈ xs, c.isDigit) (end_ : stop.isDigit = false) :
    (xs ++ stop :: tail).takeWhile Char.isDigit = xs := by
  induction xs with
  | nil => simp [end_]
  | cons c xs ih =>
    have these := List.forall_mem_cons.mp all
    simp [these.1,ih these.2]

theorem number_prefix (end_ : stop.isDigit = false) (n : Nat) (tail : List Char) :
    number stop ((toString n).toList ++ stop :: tail) = some (n,tail) := by
  have parse : (String.mk (toString n).toList).toNat? = some n := (digits n).parse
  have last : strip ((toString n).toList ++ [stop]) ((toString n).toList ++ stop :: tail) = some tail :=
    strip_iff.mpr (by simp)
  simp only [number,taken _ (digits n).digits end_,parse,Option.bind_eq_bind,Option.some_bind,last]
  rfl

theorem number_iff (end_ : stop.isDigit = false) :
    number stop src = some (n,tail) ↔ ∃ xs, Wire.Numeral n xs ∧ src = xs ++ stop :: tail := by
  constructor
  · intro ok
    obtain ⟨n,_,ok⟩ := Option.bind_eq_some.mp ok
    obtain ⟨tail,got,ok⟩ := Option.bind_eq_some.mp ok
    cases Option.some.inj ok
    exact ⟨_,digits _,by simpa using strip_iff.mp got⟩
  · rintro ⟨xs,h,rfl⟩
    have eq : (toString n).toList = xs := ((digits_iff n).mp h).symm
    rw [←eq,number_prefix end_]

end ViveProofs.Text.Fields
