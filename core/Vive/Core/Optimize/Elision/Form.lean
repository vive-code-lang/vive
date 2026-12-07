-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.IndexedAccess

namespace Vive.Core.Optimizer.Elision

/-- Sparse inequalities use mathematical integers. A variable observes
    the word in a frame home or the number of elements in a descriptor. -/
inductive Variable where
  | word (i : Nat)
  | size (i : Nat)
  deriving DecidableEq, Ord, Repr, Inhabited, Hashable

def Variable.slot : Variable → Nat | .word i | .size i => i

abbrev Terms := List (Variable × Int)
abbrev Values := Variable → Int

namespace Terms

def eval (s : Values) : Terms → Int
  | [] => 0
  | (x,k) :: xs => k * s x + eval s xs

private def insert (x : Variable) (k : Int) : Terms → Terms
  | [] => [(x,k)]
  | (y,j) :: ys =>
    if x = y then if k+j = 0 then ys else (x,k+j) :: ys
    else if compare x y == .lt then (x,k) :: (y,j) :: ys
    else (y,j) :: insert x k ys

def add (ys : Terms) (factor : Int) : Terms → Terms
  | [] => ys
  | (x,k) :: xs => add (insert x (factor*k) ys) factor xs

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

@[inline] def negativeSize : Variable × Int → Bool
  | (.size _,k) => k < 0
  | _ => false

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

structure Form where
  offset : Int := 0
  terms : Terms := []
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace Form

def eval (f : Form) (s : Values) := f.offset + f.terms.eval s
def literal (k : Int) : Form := ⟨k,[]⟩
def term (x : Variable) : Form := ⟨0,[(x,1)]⟩

def arg : Arg → Form
  | .lit n => literal n.toNat
  | .reg i => term (.word i)

/-- Add a signed multiple of another expression, coalescing equal homes. -/
def plus (f g : Form) (k : Int := 1) : Form :=
  if k == 0 then f else ⟨f.offset+k*g.offset,Terms.add f.terms k g.terms⟩

def coeff (f : Form) (x : Variable) := (f.terms.lookup x).getD 0

def within (view : Nat) (index : Arg) (width : Nat) :=
  ((term (.size view)).plus (arg index) (-1)).plus (literal width) (-1)

def fits (a : Access) := within a.owner a.index a.width

@[simp] theorem eval_literal (s : Values) : (literal n).eval s = n := by simp [eval,literal,Terms.eval]
@[simp] theorem eval_term (s : Values) : (term x).eval s = s x := by simp [eval,term,Terms.eval]

@[simp] theorem eval_plus (f g : Form) (k : Int) (s : Values) :
    (f.plus g k).eval s = f.eval s + k * g.eval s := by
  simp only [plus]
  split
  · rename_i zero
    simp only [beq_iff_eq.mp zero,Int.zero_mul,Int.add_zero]
  · simp only [eval,Terms.eval_add,Int.mul_add]; omega

/-- Nonnegative sizes and the finite word range settle some obligations
    without referring to a predecessor, including a cancelled inequality. -/

def lowerTerm (x : Variable) (k : Int) : Option Int :=
  if k ≥ 0 then some 0 else match x with
    | .word _ => some (k * (2^64-1))
    | .size _ => none

def lower : Terms → Option Int
  | [] => some 0
  | (x,k) :: xs => do return (← lowerTerm x k) + (← lower xs)

def obvious (f : Form) := (lower f.terms).any fun n => f.offset + n ≥ 0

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

theorem obvious_sound {f : Form} (range : Ranges s) (yes : f.obvious = true) : 0 ≤ f.eval s := by
  cases hit : lower f.terms with
  | none => simp [obvious,hit] at yes
  | some n =>
    have inside : 0 ≤ f.offset + n := by simpa [obvious,hit] using yes
    have := lower_ok range hit
    unfold eval
    omega

def untouched (f : Form) (writes : List Nat) := f.terms.all fun (x,_) => !writes.contains x.slot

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
end Vive.Core.Optimizer.Elision
