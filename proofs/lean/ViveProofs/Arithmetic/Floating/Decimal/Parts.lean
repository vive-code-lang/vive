-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Decimal.Exponent

/-!
# The lexer spelling determines the exact packer inputs

`collect` names the parts read by the executable decimal
conversion before it strips leading zeros. For the independent
`Literal` relation, the split yields exactly the cleaned digits
and the signed shift assigned by the original grammar. The
fractional point moves the decimal scale by the number of
fraction digits after removing their separators. This proves
uniqueness of the interpreted coefficient and shift.
-/

namespace ViveProofs.Arithmetic.Floating.Decimal

def collect (text : String) : List Char × Int :=
  let parts := (cleaned text).splitOn "e"
  let digits := parts.head!.splitOn "."
  let fraction := digits[1]?.getD ""
  ((digits.head! ++ fraction).toList, readExponent parts - Int.ofNat fraction.length)

theorem clean (cs : List Char) : cleaned (String.mk cs) = String.mk (normalized cs) :=
  congrArg String.mk (cleaning (String.mk cs))

theorem whole_parts (h : Run ds) (tail : Exponent more e) :
    collect (String.mk (ds ++ more)) = (erase ds, e) := by
  have d := (run_erased h).2
  obtain ⟨left, exp⟩ := split_power tail (erase ds) (no_e d)
  have point : (String.mk (erase ds)).splitOn "." = [String.mk (erase ds)] :=
    (Text.splitOn_one _ '.').mpr ⟨rfl, no_point d⟩
  simp only [collect, clean, normalized_append, normalize_run h, left, exp, point]
  simp [List.head!]

theorem point_parts (d : Run ds) (f : Run fs) (tail : Exponent more e) :
    collect (String.mk (ds ++ '.' :: (fs ++ more))) = (erase ds ++ erase fs, e - (erase fs).length) := by
  let body := erase ds ++ '.' :: erase fs
  have before := (run_erased d).2
  have after_ := (run_erased f).2
  have norm : normalized (ds ++ '.' :: (fs ++ more)) = body ++ normalized more := by
    rw [normalized_append, normalized_cons _ _ (by decide), normalized_append, normalize_run d, normalize_run f]
    simp [body, List.append_assoc, show '.'.toLower = '.' from rfl]
  have clear : 'e' ∉ body := by simp [body, no_e before, no_e after_]
  obtain ⟨left, exp⟩ := split_power tail body clear
  have point : (String.mk body).splitOn "." = [String.mk (erase ds),String.mk (erase fs)] :=
    (Text.splitOn_two _ '.').mpr ⟨rfl, no_point before, no_point after_⟩
  simp only [collect, clean, norm, left, exp, point]
  rfl

theorem Literal.parts (h : Literal text n e) :
    ∃ ds, Digits ds ∧ number ds = n ∧ collect (String.mk text) = (ds, e) := by
  cases h with
  | whole d power => exact ⟨_, (run_erased d).2, rfl, whole_parts d power⟩
  | point d f power => exact ⟨_, (run_erased d).2.append (run_erased f).2, rfl, point_parts d f power⟩

theorem Literal.unique (a : Literal text n e) (b : Literal text m t) : n = m ∧ e = t := by
  obtain ⟨ds,_,rfl,x⟩ := a.parts
  obtain ⟨fs,_,rfl,y⟩ := b.parts
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (x.symm.trans y)
  exact ⟨rfl,rfl⟩

end ViveProofs.Arithmetic.Floating.Decimal
