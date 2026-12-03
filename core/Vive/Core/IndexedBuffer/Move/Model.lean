-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IndexedBuffer.Operations

/-! A range move transports values from the original range, clears the
    uncovered source positions and preserves the exterior. The two
    directional recurrences justify swaps even when ranges overlap. -/
namespace Vive.Core.IndexedBuffer

namespace Move
abbrev Read (α : Type) := Nat → Option α
def inside (start length i : Nat) := start ≤ i ∧ i < start+length
instance (a n i) : Decidable (inside a n i) := inferInstanceAs (Decidable (_ ∧ _))

def effect (f : Read α) (src dst n i : Nat) :=
  if inside dst n i then f (src+(i-dst)) else if inside src n i then none else f i

def vacant (f : Read α) (src dst n : Nat) :=
  ∀ i, inside dst n i → ¬inside src n i → f i = none

theorem same (f : Read α) (a n i) : effect f a a n i = f i := by
  unfold effect
  by_cases h : inside a n i
  · rw [if_pos h,Nat.add_sub_of_le h.1]
  · rw [if_neg h,if_neg h]

theorem zero (f : Read α) (a b i) : effect f a b 0 i = f i := by
  unfold effect inside; split <;> first | omega | (split <;> first | omega | rfl)

theorem lower (lt : b ≤ a) (h : vacant f a b (n+1)) : vacant f a b n := by
  intro i hit no
  apply h i <;> unfold inside at * <;> omega

theorem higher (lt : a ≤ b) (h : vacant f a b (n+1)) : vacant f (a+1) (b+1) n := by
  intro i hit no
  apply h i <;> unfold inside at * <;> omega

def swap (f : Read α) (a b i : Nat) := if i = a then f b else if i = b then f a else f i

private theorem new_end (f : Read α) (lt : b < a) (space : vacant f a b (n+1)) :
    effect f a b n (b+n) = none := by
  unfold effect
  rw [if_neg (show ¬inside b n (b+n) by unfold inside; omega)]
  split
  · rfl
  · apply space <;> unfold inside at * <;> omega

theorem forward (f : Read α) (lt : b ≤ a) (space : vacant f a b (n+1)) (i : Nat) :
    swap (effect f a b n) (a+n) (b+n) i = effect f a b (n+1) i := by
  by_cases eq : a = b
  · subst b
    unfold swap; simp only [same]
    by_cases e : i = a+n <;> simp [e]
  have below : b < a := by omega
  unfold swap
  by_cases src : i = a+n
  · subst i
    rw [if_pos rfl,new_end f below space]
    unfold effect
    rw [if_neg (by unfold inside; omega),if_pos (by unfold inside; omega)]
  rw [if_neg src]
  by_cases dst : i = b+n
  · subst i
    rw [if_pos rfl]
    unfold effect
    rw [if_neg (by unfold inside; omega),if_neg (by unfold inside; omega),if_pos (by unfold inside; omega)]
    congr 1; omega
  rw [if_neg dst]
  have a_ : inside a n i ↔ inside a (n+1) i := by unfold inside; omega
  have b_ : inside b n i ↔ inside b (n+1) i := by unfold inside; omega
  simp only [effect,a_,b_]

private theorem new_start (f : Read α) (lt : a < b) (space : vacant f a b (n+1)) :
    effect f (a+1) (b+1) n b = none := by
  unfold effect
  rw [if_neg (show ¬inside (b+1) n b by unfold inside; omega)]
  split
  · rfl
  · apply space <;> unfold inside at * <;> omega

theorem backward (f : Read α) (lt : a < b) (space : vacant f a b (n+1)) (i : Nat) :
    swap (effect f (a+1) (b+1) n) a b i = effect f a b (n+1) i := by
  unfold swap
  by_cases src : i = a
  · subst i
    rw [if_pos rfl,new_start f lt space]
    unfold effect
    rw [if_neg (by unfold inside; omega),if_pos (by unfold inside; omega)]
  rw [if_neg src]
  by_cases dst : i = b
  · subst i
    rw [if_pos rfl]
    unfold effect
    rw [if_neg (by unfold inside; omega),if_neg (by unfold inside; omega),if_pos (by unfold inside; omega)]
    simp
  rw [if_neg dst]
  have a_ : inside (a+1) n i ↔ inside a (n+1) i := by unfold inside; omega
  have b_ : inside (b+1) n i ↔ inside b (n+1) i := by unfold inside; omega
  simp only [effect,a_,b_]
  split
  · rw [show a+1+(i-(b+1)) = a+(i-b) by unfold inside at *; omega]
  · rfl
end Move

end Vive.Core.IndexedBuffer
