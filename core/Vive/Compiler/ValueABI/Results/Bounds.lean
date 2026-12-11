-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Comparison.Proof
import Vive.Compiler.ValueABI.Scalar

/-! The tests generated for scalar domains, tags and padding compare
unsigned words to constants. An interval inferred from these facts
can discharge weaker bounds on the same word. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core.IR

structure Fact where
  test : Test
  taken : Bool
  deriving DecidableEq

abbrev Facts := List Fact

def Holds (w : Words) (fs : Facts) := ∀ f ∈ fs, f.test.run w = f.taken

@[simp] theorem holds_nil : Holds w [] := by simp [Holds]
@[simp] theorem holds_cons : Holds w (f :: fs) ↔ f.test.run w = f.taken ∧ Holds w fs := by simp [Holds]
@[simp] theorem holds_append : Holds w (xs ++ ys) ↔ Holds w xs ∧ Holds w ys := by
  simp [Holds,or_imp,forall_and]

def flip : Atom → Atom
  | .word i => .biased i
  | .biased i => .word i
  | .constant x => .constant (x ^^^ sign)

theorem flip_get (a : Atom) : (flip a).get w = a.get w ^^^ sign := by
  cases a <;> simp [flip,Atom.get,UInt64.xor_assoc]

structure Interval where
  lo : Nat := 0
  hi : Nat := 2^64-1
  deriving Repr

namespace Interval

def full : Interval := {}
def exact (n : Nat) : Interval := ⟨n,n⟩
def Covers (i : Interval) (v : UInt64) := i.lo ≤ v.toNat ∧ v.toNat ≤ i.hi
def meets (a b : Interval) : Interval := ⟨max a.lo b.lo,min a.hi b.hi⟩
def hull (a b : Interval) : Interval := ⟨min a.lo b.lo,max a.hi b.hi⟩

theorem any (v : UInt64) : full.Covers v := by
  have := v.toNat_lt
  simp only [Covers,full]
  omega

theorem known (v : UInt64) : (exact v.toNat).Covers v := by simp [Covers,exact]

theorem meet (a : Covers i v) (b : Covers j v) : Covers (meets i j) v := by
  simp only [Covers,meets] at *
  omega

theorem hull_cover (h : Covers i v ∨ Covers j v) : Covers (hull i j) v := by
  simp only [Covers,hull] at *
  omega

def biased (i : Interval) : Interval :=
  if i.hi < 2^63 then ⟨i.lo+2^63,i.hi+2^63⟩
  else if 2^63 ≤ i.lo then ⟨i.lo-2^63,i.hi-2^63⟩ else full

theorem bias_cover (h : Covers i v) : Covers i.biased (v ^^^ sign) := by
  unfold biased
  split
  · simp only [Covers,toggle] at *
    split <;> omega
  · split
    · simp only [Covers,toggle] at *
      split <;> omega
    · exact any _

private def related (v : Interval) (r : WordRelation) : Interval :=
  -- Disequality excludes zero only when the other operand must be zero.
  let lo := if r = .different then v.hi else v.lo
  ⟨r.lowerBound lo, r.upperBound v.hi⟩

private theorem related_cover (known : Covers v y) (h : WordRelation.holds r x.toNat y.toNat) :
    Covers (related v r) x := by
  have top := x.toNat_lt
  cases r <;> cases hi : v.hi <;>
    simp_all [related, Covers, WordRelation.holds, WordRelation.lowerBound, WordRelation.upperBound] <;> omega

def tested (v : Interval) (op : Cmp) (taken : Bool) : Interval :=
  related v (op.edge taken)

theorem tested_cover (known : Covers v y) (h : Cmp.eval op x y = b) : Covers (tested v op b) x :=
  related_cover known ((op.edge_iff b x y).mpr h)

def reversed (v : Interval) (op : Cmp) (taken : Bool) : Interval :=
  related v (op.edge taken).flip

theorem reversed_cover (known : Covers v y) (h : Cmp.eval op y x = b) : Covers (reversed v op b) x :=
  related_cover known (WordRelation.flip_sound ((op.edge_iff b y x).mpr h))

private def refine (target : Atom) (f : Fact) : Interval :=
  match f.test.a, f.test.b with
  | a,.constant y => if a = target then tested (exact y.toNat) f.test.op f.taken else full
  | .constant y,b => if b = target then reversed (exact y.toNat) f.test.op f.taken else full
  | _,_ => full

private theorem refine_cover (h : f.test.run w = f.taken) : Covers (refine t f) (t.get w) := by
  unfold refine
  split
  · split
    · apply tested_cover (known _)
      simp only [Test.run, *,Atom.get] at h
      exact h
    · exact any _
  · split
    · apply reversed_cover (known _)
      simp only [Test.run, *,Atom.get] at h
      exact h
    · exact any _
  · exact any _

private def fromFacts (t : Atom) : Facts → Interval
  | [] => full
  | f::fs => (refine t f).meets (fromFacts t fs)

private theorem facts_cover (fs : Holds w facts) : Covers (fromFacts a facts) (a.get w) := by
  induction facts with
  | nil => exact any _
  | cons _ _ ih =>
    obtain ⟨head,tail⟩ := holds_cons.mp fs
    exact meet (refine_cover head) (ih tail)

def bound (fs : Facts) (a : Atom) : Interval :=
  match a with
  | .constant c => exact c.toNat
  | _ => (fromFacts a fs).meets (fromFacts (flip a) fs).biased

theorem bound_cover (fs : Holds w facts) : Covers (bound facts a) (a.get w) := by
  unfold bound
  split
  · exact known _
  · apply meet (facts_cover fs)
    have h := bias_cover (facts_cover (a := flip a) fs)
    simpa [flip_get,UInt64.xor_assoc] using h

def decideTest (a b : Interval) : Cmp → Option Bool
  | .le => if a.hi ≤ b.lo then some true else if b.hi < a.lo then some false else none
  | .lt => if a.hi < b.lo then some true else if b.hi ≤ a.lo then some false else none
  | .eq =>
    if a.hi < b.lo ∨ b.hi < a.lo then some false
    else if a.hi ≤ b.lo ∧ b.hi ≤ a.lo then some true else none

theorem decision (l : Covers a x) (r : Covers b y) (h : decideTest a b op = some yes) : op.eval x y = yes := by
  unfold Covers at l r
  cases op <;> simp only [decideTest] at h
  all_goals split at h <;> (try split at h) <;> cases h <;>
    simp [Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,← UInt64.toNat_inj] <;> omega

end Interval
end Vive.Compiler.ValueABI.Results
