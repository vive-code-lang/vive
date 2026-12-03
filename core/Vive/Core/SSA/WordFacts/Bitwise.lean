-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Meaning

/-! Bitwise transfers of the SSA word analysis. -/
namespace Vive.Core.SSA.WordFacts
variable {x y : UInt64} {a b : Known}

theorem both (p : Matches a x) (q : Matches b y) :
    Matches (bitwise (a.zeros ||| b.zeros) (a.ones &&& b.ones)) (x &&& y) := by
  apply named
  constructor <;> intro i h
  · rw [bit_or,Bool.or_eq_true] at h
    rcases h with h | h <;> simp_all only [bit_and,p.bits.clear,q.bits.clear,Bool.false_and,Bool.and_false]
  · rw [bit_and,Bool.and_eq_true] at h
    rw [bit_and,p.bits.set i h.1,q.bits.set i h.2]; rfl

theorem either (p : Matches a x) (q : Matches b y) :
    Matches (bitwise (a.zeros &&& b.zeros) (a.ones ||| b.ones)) (x ||| y) := by
  apply named
  constructor <;> intro i h
  · rw [bit_and,Bool.and_eq_true] at h
    rw [bit_or,p.bits.clear i h.1,q.bits.clear i h.2]; rfl
  · rw [bit_or,Bool.or_eq_true] at h
    rcases h with h | h <;> simp_all only [bit_or,p.bits.set,q.bits.set,Bool.true_or,Bool.or_true]

theorem different (p : Matches a x) (q : Matches b y) :
    Matches (bitwise ((a.zeros &&& b.zeros) ||| (a.ones &&& b.ones))
      ((a.zeros &&& b.ones) ||| (a.ones &&& b.zeros))) (x ^^^ y) := by
  apply named
  constructor <;> intro i h
  all_goals
    simp only [bit_or,bit_and,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨h,k⟩ | ⟨h,k⟩ <;> simp [bit_xor,p.bits.set,q.bits.set,p.bits.clear,q.bits.clear,h,k]

end Vive.Core.SSA.WordFacts
