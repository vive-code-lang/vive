-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Diamond

/-! A strong diamond compares a completed computation to any other
    prefix from the same state. The prefix can finish at the original
    terminal state in precisely the remaining number of steps. -/
namespace ViveProofs.Concurrency.Interference

def Diamond (R : α → α → Prop) := ∀ {a b c}, R a b → R a c → b = c ∨ ∃ d, R b d ∧ R c d

def Normal (R : α → α → Prop) (x : α) := ∀ {y}, ¬R x y

inductive Chain (R : α → α → Prop) : α → Nat → α → Prop where
  | stop : Chain R x 0 x
  | next (step : R x y) (suffix : Chain R y n z) : Chain R x (n+1) z

theorem Chain.append (a : Chain R x i y) (b : Chain R y j z) : Chain R x (i+j) z := by
  induction a with
  | stop => simpa using b
  | next one _ ih => simpa only [Nat.succ_add] using Chain.next one (ih b)

theorem Chain.map {R : α → α → Prop} {S : β → β → Prop} (c : Chain R x n y) (f : α → β) (link : ∀ {a b}, R a b → S (f a) (f b)) : Chain S (f x) n (f y) := by
  induction c with
  | stop => exact .stop
  | next one _ ih => exact .next (link one) ih

theorem Chain.zero (h : Chain R a 0 b) : a = b := by cases h; rfl

/-- A preferred transition can move ahead of any competing step.
    Its residual remains preferred until the same transition occurs. -/
def Priority (S R : α → α → Prop) := ∀ {a b c}, S a b → R a c → b = c ∨ ∃ d, R b d ∧ S c d

theorem Chain.prefer (h : Chain R a k x) (square : Priority S R) (terminal : Normal S x) (take : S a b) :
    ∃ n, k = n+1 ∧ Chain R b n x := by
  induction h generalizing b with
  | stop => exact (terminal take).elim
  | next step tail ih =>
    rcases square take step with rfl | ⟨_,ba,ab⟩
    · exact ⟨_,rfl,tail⟩
    · obtain ⟨_,rfl,rest⟩ := ih terminal ab
      exact ⟨_,rfl,.next ba rest⟩

theorem Chain.remove (h : Chain R a k x) (diamond : Diamond R) (terminal : Normal R x) (take : R a b) :
    ∃ n, k = n+1 ∧ Chain R b n x := h.prefer diamond terminal take

theorem Chain.remaining (finish : Chain R a k x) (diamond : Diamond R) (terminal : Normal R x) (run : Chain R a n b) :
    ∃ l, k = n+l ∧ Chain R b l x := by
  induction run generalizing k with
  | stop => exact ⟨_,by omega,finish⟩
  | next step _ ih =>
    obtain ⟨_,rfl,tail⟩ := finish.remove diamond terminal step
    obtain ⟨_,len,more⟩ := ih tail
    exact ⟨_,by omega,more⟩

theorem Chain.terminal (h : Chain R a k x) (terminal : Normal R a) : k = 0 ∧ a = x := by
  cases h with
  | stop => exact ⟨rfl,rfl⟩
  | next step => exact (terminal step).elim

end ViveProofs.Concurrency.Interference
