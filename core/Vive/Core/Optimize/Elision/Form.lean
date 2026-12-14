-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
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

namespace Terms

/-- Propagating an inequality or changing its offset can preserve the linear part. -/
@[inline] private def decEq (xs ys : Terms) : Decidable (xs = ys) :=
  withPtrEqDecEq xs ys fun _ => decidable_of_iff (xs == ys) beq_iff_eq

def insert (x : Variable) (k : Int) : Terms → Terms
  | [] => [(x,k)]
  | (y,j) :: ys =>
    if x = y then if k+j = 0 then ys else (x,k+j) :: ys
    else if compare x y == .lt then (x,k) :: (y,j) :: ys
    else (y,j) :: insert x k ys

def add (ys : Terms) (factor : Int) : Terms → Terms
  | [] => ys
  | (x,k) :: xs => add (insert x (factor*k) ys) factor xs

@[inline] def negativeSize : Variable × Int → Bool
  | (.size _,k) => k < 0
  | _ => false

/-- A term can observe the word or extent of its frame slot. -/
def Untouched (writes : List Nat) (xs : Terms) : Prop :=
  ∀ term ∈ xs, term.1.slot ∉ writes

instance : Decidable (Untouched writes xs) :=
  if empty : writes.isEmpty then isTrue (by simp [Untouched,List.isEmpty_iff.mp empty])
  else
    letI (term : Variable × Int) : Decidable (term.1.slot ∉ writes) :=
      decidable_of_iff (!writes.contains term.1.slot) (by simp [List.contains_iff_mem])
    Certification.decideAll xs

end Terms

structure Form where
  offset : Int := 0
  terms : Terms := []
  deriving Repr, Inhabited, Hashable

/-- Carried bounds often share a form or its list of terms. -/
instance : DecidableEq Form := fun a b =>
  withPtrEqDecEq a b fun _ =>
    letI := Terms.decEq a.terms b.terms
    decidable_of_iff (a.offset = b.offset ∧ a.terms = b.terms) (by cases a; cases b; simp)

namespace Form

/-- With the same terms, a smaller or equal offset gives at least as strong a bound. -/
def subsumes (f g : Form) : Bool :=
  letI := Terms.decEq f.terms g.terms
  decide (f.offset ≤ g.offset ∧ f.terms = g.terms)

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

/-- Nonnegative sizes and the finite word range settle some obligations
    without referring to a predecessor, including a cancelled inequality. -/
def lowerTerm (x : Variable) (k : Int) : Option Int :=
  if k ≥ 0 then some 0 else match x with
    | .word _ => some (k * IntegerBounds.upper false 64)
    | .size _ => none

def lower : Terms → Option Int
  | [] => some 0
  | (x,k) :: xs => do return (← lowerTerm x k) + (← lower xs)

/-- A negative size coefficient has no finite lower bound. A negative
    word coefficient requires an offset of at least the largest word.
    Smaller offsets need only the signs of the coefficients. -/
def obvious (f : Form) :=
  f.offset ≥ 0 && (f.terms.all (fun t => 0 ≤ t.2) ||
    (f.offset ≥ IntegerBounds.upper false 64 && (lower f.terms).any fun n => f.offset + n ≥ 0))

abbrev Untouched (f : Form) (writes : List Nat) := Terms.Untouched writes f.terms

end Form
end Vive.Core.Optimizer.Elision
