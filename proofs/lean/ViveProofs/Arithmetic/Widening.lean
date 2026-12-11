-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Projection
import Vive.Core.Optimize.Loops.Ordered.Body
import ViveProofs.Arithmetic.Evaluation

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Surface.Frame

private theorem cast_exact (fit : InRange r n) (dst : Representable d)
    (lower : d.lo ≤ n) (upper : n ≤ d.hi) :
    (IntOp.mk .cast r d).eval (intWord n) (intWord n) = some (intWord n) := by
  rw [eval_eq (.mk .cast r d) n n dst fit fit]
  simp [meaning, checked, lower, upper]

/-- Every checked conversion traversed by a bulk transfer is an identity
    on the range supplied by its load, even if the types narrow. -/
theorem load_cast_exact (allowed : Loops.Ordered.preservesLoad layout rep d)
    (dst : Representable d) (input : 0 ≤ n ∧ n ≤ (layout.maxValue.toNat : Int)) :
    (IntOp.mk .cast rep d).eval (intWord n) (intWord n) = some (intWord n) := by
  have low : rep.lower ≤ 0 := by
    obtain ⟨signed, width⟩ := rep
    cases signed <;> cases width <;> decide
  simp [Loops.Ordered.preservesLoad] at allowed
  apply cast_exact (dst := dst)
  · unfold InRange
    omega
  · omega
  · omega

/-- The same bounded loads survive a bit conversion. The source word
    already denotes a nonnegative integer within both representations. -/
theorem load_bits_exact (allowed : Loops.Ordered.preservesLoad layout rep d)
    (dst : Representable d) (input : 0 ≤ n ∧ n ≤ (layout.maxValue.toNat : Int)) :
    (IntOp.mk .bits rep d).eval (intWord n) (intWord n) = some (intWord n) := by
  have exactValue := load_cast_exact allowed dst input
  simp +decide [IntOp.eval, IntFn.checked] at exactValue ⊢
  exact exactValue.2

/-- Copying instead of converting preserves the exact declared range. -/
theorem identity_exact (shapes : RecordShapes) (same : shapes.integerFit (some u) (some v) = .identity)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y) : a = b := by
  by_cases names : u = v
  · subst v
    exact Option.some.inj (source.symm.trans target)
  by_cases types : a = b
  · exact types
  by_cases fits : y.lo ≤ x.lo ∧ x.hi ≤ y.hi <;>
    simp [RecordShapes.integerFit, Id.run, names, source, target, types, left, right, fits] at same

/-- Pairing compares only declared operand types. It runs at most one
    conversion, into the other operand's domain. -/
theorem integer_operands {m : Type → Type} [Monad m] [LawfulMonad m] (shapes : RecordShapes)
    (cast : String → String → IntDomain → m String) :
    let paired := shapes.integerOperands x y left right cast
    paired = pure (x,y) ∨ ∃ a b d, left = some a ∧ right = some b ∧
      ((shapes.widening? a b = some d ∧ paired = (do return (← cast x b d,y))) ∨
       (shapes.widening? b a = some d ∧ paired = (do return (x,← cast y a d)))) := by
  cases left <;> cases right <;> try exact .inl rfl
  rename_i a b
  simp only [RecordShapes.integerOperands]
  cases h : shapes.widening? a b with
  | some d => exact .inr ⟨a,b,d,rfl,rfl,.inl ⟨h,rfl⟩⟩
  | none =>
    cases k : shapes.widening? b a with
    | none => exact .inl (by simp)
    | some d => exact .inr ⟨a,b,d,rfl,rfl,.inr ⟨k,by simp⟩⟩

private theorem widening_contains (shapes : RecordShapes) (allowed : shapes.widening? u v = some y)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (input : x.contains n) : y.contains n := by
  have bounds : y.lo ≤ x.lo ∧ x.hi ≤ y.hi := by
    by_cases h : y.lo ≤ x.lo ∧ x.hi ≤ y.hi
    · exact h
    · unfold RecordShapes.widening? RecordShapes.integerFit at allowed
      simp only [source,target,left,right,if_neg h] at allowed
      by_cases names : u = v <;> by_cases types : a = b <;>
        simp [names, types, Id.run, IntegerFit.promotion?] at allowed
  simp [IntDomain.contains] at input ⊢
  omega

/-- A conversion into a domain containing the input domain preserves its value. -/
theorem widening_exact (shapes : RecordShapes) (allowed : shapes.widening? u v = some y)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (src : Representable x) (dst : Representable y) (input : x.contains n) :
    (IntOp.mk .cast x.rep y).eval (intWord n) (intWord n) = some (intWord n) := by
  have contains := widening_contains shapes allowed source target left right input
  have fit := range_of_contains src input
  simp [IntDomain.contains] at contains
  exact cast_exact fit dst contains.1 contains.2

/-- For any source encoding, a widening bit conversion publishes the
    canonical word for its signed or unsigned value. Reading the result
    through the destination representation recovers that value. -/
theorem widening_bits_exact (shapes : RecordShapes) (allowed : shapes.widening? u v = some y)
    (source : shapes.scalar? u = some a) (target : shapes.scalar? v = some b)
    (left : a.intDomain? = some x) (right : b.intDomain? = some y)
    (dst : Representable y) (input : x.contains (x.rep.decode raw)) :
    (IntOp.mk .bits x.rep y).eval raw raw = some (intWord (x.rep.decode raw)) ∧
      y.rep.decode (intWord (x.rep.decode raw)) = x.rep.decode raw := by
  have contains := widening_contains shapes allowed source target left right input
  have identity := decode_exact y.rep _ (range_of_contains dst contains)
  refine ⟨?_, identity⟩
  simp +decide [IntOp.eval, IntFn.checked, identity]

private theorem encoded_value (valid : Representable d) (low : 0 ≤ d.lo) (fits : d.contains v) :
    ((intWord v).toNat : Int) = v := by
  have limit : d.rep.upper < 2^64 := by
    obtain ⟨signed,width⟩ := d.rep
    cases signed <;> cases width <;> decide
  have upper := valid.2.2
  simp [IntDomain.contains] at fits
  have positive : 0 ≤ v := by omega
  have small : v < 2^64 := by omega
  rw [encode_nat,Int.emod_eq_of_lt positive small]
  exact Int.toNat_of_nonneg positive

/-- A nonnegative domain and a literal admitted by that domain have
    exactly the same equality and order in their word encodings. -/
theorem direct_word_test (cmp : IR.Cmp) (valid : Representable d) (low : 0 ≤ d.lo)
    (left : d.contains a) (right : d.contains b) :
    (IntOp.mk (match cmp with | .eq => .eq | .lt => .lt | .le => .le) d.rep d).eval
      (intWord a) (intWord b) = some (if cmp.eval (intWord a) (intWord b) then 1 else 0) := by
  have x := encoded_value valid low left
  have y := encoded_value valid low right
  have eqv : intWord a = intWord b ↔ a = b := by rw [← UInt64.toNat_inj]; omega
  have ltv : intWord a < intWord b ↔ a < b := by rw [UInt64.lt_iff_toNat_lt]; omega
  have lev : intWord a ≤ intWord b ↔ a ≤ b := by rw [UInt64.le_iff_toNat_le]; omega
  rw [eval_eq _ a b valid (range_of_contains valid left) (range_of_contains valid right)]
  cases cmp <;> simp [meaning,IR.Cmp.eval,eqv,ltv,lev] <;> split <;> rfl

end ViveProofs.Arithmetic
