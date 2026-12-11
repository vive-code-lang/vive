-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Elision.Rule

/-! Interpret sparse inequalities over mathematical integers and justify
    the reduction of a demand across one instruction. -/
namespace Vive.Core.Optimizer.Elision

abbrev Values := Variable → Int

namespace Terms

def eval (s : Values) : Terms → Int
  | [] => 0
  | (x,k) :: xs => k * s x + eval s xs

private theorem eval_insert (s : Values) (xs : Terms) (x : Variable) (k : Int) :
    eval s (insert x k xs) = k * s x + eval s xs := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨y,j⟩ := pair
    simp only [insert]
    split
    · subst y
      have merge := Int.add_mul k j (s x)
      split
      · rename_i zero
        rw [zero,Int.zero_mul] at merge
        simp only [eval]; omega
      · simp only [eval]; omega
    · split
      · rfl
      · simp only [eval,ih]; omega

theorem eval_add (s : Values) (xs ys : Terms) (k : Int) :
    eval s (add ys k xs) = eval s ys + k * eval s xs := by
  induction xs generalizing ys with
  | nil => simp [add,eval]
  | cons pair tail ih =>
    obtain ⟨x,c⟩ := pair
    simp only [add,ih,eval_insert,eval,Int.mul_assoc,Int.mul_add]
    omega

private theorem size_insert_word (xs : Terms) :
    (.size i,k) ∈ insert (.word j) v xs ↔ (.size i,k) ∈ xs := by
  induction xs with
  | nil => simp [insert]
  | cons pair tail ih =>
    obtain ⟨x,c⟩ := pair
    simp only [insert]
    split
    · subst x; split <;> simp
    · split <;> simp [ih]

theorem size_add_words (ys : Terms) (scale : Int) (xs : Terms)
    (words : ∀ i k, (.size i,k) ∉ xs) :
    (.size i,k) ∈ add ys scale xs ↔ (.size i,k) ∈ ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨v,c⟩ := pair
    cases v with
    | size j => exact (words j c (by simp)).elim
    | word j => simp at words; rw [add,ih _ words,size_insert_word]

private theorem insert_sizes (xs : Terms) (weight : ∀ i, x = .size i → k ≤ 0)
    (out : (insert x k xs).any negativeSize = false) : xs.any negativeSize = false := by
  induction xs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨y,c⟩ := pair
    simp only [insert] at out
    split at out
    · subst y
      split at out <;> cases x <;> simp_all [negativeSize] <;> omega
    · split at out <;> simp_all

/-- Subtracting an instruction inequality cannot remove a negative
    extent term, even if the input list has duplicate variables. -/
theorem add_sizes (ys xs : Terms) (unit : ∀ i k, (.size i,k) ∈ xs → k = 1) (neg : scale ≤ 0)
    (out : (add ys scale xs).any negativeSize = false) : ys.any negativeSize = false := by
  induction xs generalizing ys with
  | nil => exact out
  | cons pair xs ih =>
    obtain ⟨v,c⟩ := pair
    apply insert_sizes ys (x := v) (k := scale*c)
    · intro i e; rw [unit i c (by simp [e]),Int.mul_one]; exact neg
    · exact ih _ (fun i k member => unit i k (.tail _ member)) out

end Terms

namespace Form

def eval (f : Form) (s : Values) := f.offset + f.terms.eval s

@[simp] theorem eval_literal (s : Values) : (literal n).eval s = n := by simp [eval,literal,Terms.eval]
@[simp] theorem eval_term (s : Values) : (term x).eval s = s x := by simp [eval,term,Terms.eval]

@[simp] theorem eval_plus (f g : Form) (k : Int) (s : Values) :
    (f.plus g k).eval s = f.eval s + k * g.eval s := by
  simp only [plus]
  split
  · rename_i zero
    simp only [beq_iff_eq.mp zero,Int.zero_mul,Int.add_zero]
  · simp only [eval,Terms.eval_add,Int.mul_add]; omega

structure Ranges (s : Values) : Prop where
  word : ∀ i, 0 ≤ s (.word i) ∧ s (.word i) < 2^64
  size : ∀ i, 0 ≤ s (.size i)

private theorem lowerTerm_ok (range : Ranges s) (known : lowerTerm x k = some b) : b ≤ k * s x := by
  simp only [lowerTerm] at known
  split at known
  · cases known
    have nonneg : 0 ≤ s x := by cases x with
      | word i => exact (range.word i).1
      | size i => exact range.size i
    exact Int.mul_nonneg (by assumption) nonneg
  · cases x with
    | size => contradiction
    | word i =>
      cases known
      have upper := (range.word i).2
      exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)

private theorem lower_ok (range : Ranges s) (known : lower xs = some n) : n ≤ Terms.eval s xs := by
  induction xs generalizing n with
  | nil => cases known; exact Int.le_refl _
  | cons pair tail ih =>
    obtain ⟨x,k⟩ := pair
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at known
    obtain ⟨_,a,_,b,rfl⟩ := known
    exact Int.add_le_add (lowerTerm_ok range a) (ih b)

private theorem lower_sign (xs : Terms) :
    if xs.all (fun t => 0 ≤ t.2) then lower xs = some 0
    else ∀ n, lower xs = some n → n ≤ -(2^64-1) := by
  induction xs with
  | nil => simp [lower]
  | cons pair tail ih =>
    obtain ⟨x,k⟩ := pair
    by_cases sign : 0 ≤ k
    · simp only [List.all_cons,sign,decide_true,Bool.true_and]
      simpa [sign,lower,lowerTerm] using ih
    simp only [List.all_cons,sign,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    intro n hit
    simp only [lower,Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨a,ha,b,hb,rfl⟩ := hit
    have nonpos : b ≤ 0 := by
      split at ih
      · rw [ih] at hb; cases hb; exact Int.le_refl _
      · have := ih b hb; omega
    cases x <;> simp [lowerTerm,sign] at ha
    omega

/-- Testing coefficient signs preserves the full lower-bound decision. -/
theorem obvious_iff {f : Form} :
    f.obvious ↔ ∃ n, lower f.terms = some n ∧ 0 ≤ f.offset + n := by
  have bound := lower_sign f.terms
  split at bound <;> rename_i good
  · simp [obvious,good,bound]
  · cases hit : lower f.terms with
    | none => simp [obvious,good,hit]
    | some n =>
      have := bound n hit
      simp [obvious,good,hit]
      omega

theorem obvious_sound {f : Form} (range : Ranges s) (yes : f.obvious = true) : 0 ≤ f.eval s := by
  obtain ⟨n,hit,inside⟩ := obvious_iff.mp yes
  have := lower_ok range hit
  unfold eval
  omega

theorem frame (unchanged : ∀ x : Variable, x.slot ∉ writes → s x = t x)
    (keep : untouched f writes = true) : f.eval s = f.eval t := by
  have terms : ∀ xs : Terms, (xs.all fun (x,_) => !writes.contains x.slot) =
      true → Terms.eval s xs = Terms.eval t xs := by
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons pair tail ih =>
      obtain ⟨x,k⟩ := pair
      intro all
      obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp all
      have apart : x.slot ∉ writes := by simpa [List.contains_iff_mem] using here
      simp only [Terms.eval,unchanged x apart,ih rest]
  exact congrArg (f.offset + ·) (terms _ keep)

end Form

def Rule.valid (r : Rule) (s t : Values) :=
  0 ≤ r.needs.eval s → 0 ≤ r.after.eval t + r.before.eval s

theorem Rule.reduce_sound (r : Rule) (eq : ∀ x : Variable, x.slot ∉ writes → t x = s x)
    (bound : Form.Ranges s) (valid : r.valid s t) (hit : r.reduce g writes k = some required)
    (previous : ∀ f ∈ required, 0 ≤ f.eval s) : 0 ≤ g.eval t := by
  unfold reduce at hit
  dsimp only at hit
  split at hit <;> try contradiction
  rename_i kept
  let rest := g.plus r.after (-(k:Int))
  have same : rest.eval t = rest.eval s := Form.frame eq kept
  have both : 0 ≤ (rest.plus r.before (-(k:Int))).eval s ∧ 0 ≤ r.needs.eval s := by
    split at hit
    · rename_i yes
      cases hit
      exact ⟨previous _ (by simp [rest]),Form.obvious_sound bound yes⟩
    · cases hit
      exact ⟨previous _ (by simp [rest]),previous _ (by simp)⟩
  have scaled := Int.mul_nonneg (show 0 ≤ (k : Int) by omega) (valid both.2)
  have reduced := both.1
  rw [Form.eval_plus,← same] at reduced
  simp only [rest,Form.eval_plus,Int.neg_mul,Int.mul_add] at reduced scaled
  omega

end Vive.Core.Optimizer.Elision
