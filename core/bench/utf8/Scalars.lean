import Std

namespace Vive.Std.Utf8

/-- These endpoints are the lead and continuation tests in utf8_validate. -/
theorem two_scalar {a b : Nat} (lead : 194 ≤ a ∧ a ≤ 223) (tail : 128 ≤ b ∧ b ≤ 191) :
    let cp := (a - 192) * 64 + (b - 128)
    128 ≤ cp ∧ cp < 2048 := by
  dsimp only
  omega

theorem three_scalar {a b c : Nat} (lead : 224 ≤ a ∧ a ≤ 239)
    (second : 128 ≤ b ∧ b ≤ 191) (third : 128 ≤ c ∧ c ≤ 191)
    (shortest : a = 224 → 160 ≤ b) (surrogate : a = 237 → b ≤ 159) :
    let cp := (a - 224) * 4096 + (b - 128) * 64 + (c - 128)
    2048 ≤ cp ∧ cp < 65536 ∧ (cp < 55296 ∨ 57344 ≤ cp) := by
  dsimp only
  by_cases low : a = 224 <;> by_cases around : a = 237 <;> omega

theorem four_scalar {a b c d : Nat} (lead : 240 ≤ a ∧ a ≤ 244)
    (second : 128 ≤ b ∧ b ≤ 191) (third : 128 ≤ c ∧ c ≤ 191) (fourth : 128 ≤ d ∧ d ≤ 191)
    (shortest : a = 240 → 144 ≤ b) (ceiling : a = 244 → b ≤ 143) :
    let cp := (a - 240) * 262144 + (b - 128) * 4096 + (c - 128) * 64 + (d - 128)
    65536 ≤ cp ∧ cp ≤ 1114111 := by
  dsimp only
  by_cases low : a = 240 <;> by_cases high : a = 244 <;> omega

#print axioms two_scalar
#print axioms three_scalar
#print axioms four_scalar
end Vive.Std.Utf8
