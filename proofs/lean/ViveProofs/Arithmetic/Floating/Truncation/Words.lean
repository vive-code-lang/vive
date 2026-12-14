-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Truncation

/-! Interpretation of the truncation guard and low output word. -/
namespace ViveProofs.Arithmetic.Floating.Truncation
open Vive.Core Vive.IEEE
open Vive.Core.Truncation (Words)

def words : Words UInt64 Bool := ⟨id, IR.Bin.eval, IR.Cmp.eval,(· || ·),fun a b => !b && a,fun b x y => if b then x else y⟩

structure Interprets (s : Words A B) (w : A → UInt64 → Prop) (t : B → Bool → Prop) : Prop where
  lit a : w (s.lit a) a
  bin (f : IR.Bin) : w x a → w y b → w (s.bin f x y) (f.eval a b)
  cmp (f : IR.Cmp) : w x a → w y b → t (s.cmp f x y) (f.eval a b)
  either : t x a → t y b → t (s.either x y) (a || b)
  andNot : t x a → t y b → t (s.andNot x y) (!b && a)
  select : t k j → w x a → w y b → w (s.select k x y) (if j then a else b)

private theorem Interprets.key (h : Interprets s w t) (input : w x a) :
    w (s.key p x) (words.key p a) := by
  unfold Words.key Words.mag
  split <;> exact h.bin _ input (h.lit _)

theorem Interprets.below (h : Interprets s w t) (input : w x a) :
    t (s.below p x r) (words.below p a r) := by
  cases r <;> unfold Words.below Words.one
  all_goals repeat first | exact input | exact h.key input | apply h.lit | apply h.cmp | apply h.bin

theorem Interprets.held (h : Interprets s w t) (input : w x a) (held : t low flag) :
    t (s.outside p x low r) (words.outside p a flag r) ∧ w (s.result p x low d) (words.result p a flag d) := by
  constructor
  · cases r <;> unfold Words.outside
    all_goals repeat first | exact held | exact input | exact h.key input | apply h.lit | apply h.bin | apply h.cmp | apply h.either | apply h.andNot | apply h.select
  · have mag : w (s.mag p x) (words.mag p a) := h.bin _ input (h.lit _)
    have n : w (s.absolute p (s.mag p x)) (words.absolute p (words.mag p a)) := by
      unfold Words.absolute
      repeat first | exact mag | apply h.lit | apply h.bin
    have restored : w (s.signed p x (s.absolute p (s.mag p x)))
        (words.signed p a (words.absolute p (words.mag p a))) := by
      unfold Words.signed
      repeat first | exact input | exact n | apply h.lit | apply h.bin
    unfold Words.result
    by_cases zero : d.lo ≤ 0 ∧ 0 ≤ d.hi
    · rw [if_pos zero,if_pos zero]
      apply h.select held (h.lit _)
      split <;> first | exact n | split <;> first | exact h.bin _ (h.lit _) n | exact restored
    · rw [if_neg zero,if_neg zero]
      split <;> first | exact n | split <;> first | exact h.bin _ (h.lit _) n | exact restored

theorem Interprets.read (h : Interprets s w t) (input : w x a) :
    let r := Vive.Core.Truncation.range p d
    t (s.refuses p x r) (words.refuses p a r) ∧ w (s.value p x d) (words.value p a d) :=
  h.held input (h.below input)

end ViveProofs.Arithmetic.Floating.Truncation
