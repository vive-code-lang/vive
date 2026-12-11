-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.WordFacts.Bitwise
import Vive.Core.SSA.WordFacts.Shift
import Vive.Core.IR.Comparison.Proof

/-! Soundness of the native SSA transfers for arbitrary input facts.
    The word in the Reference semantics must satisfy both the
    interval and bit-pattern components of the result. -/
namespace Vive.Core.SSA.WordFacts
variable {a b : Known} {x y : UInt64}

theorem binary (p : Matches a x) (q : Matches b y) (op : IR.Bin) : Matches (binKnown op a b) (op.eval x y) := by
  unfold binKnown
  split
  · rename_i both_
    simp only [Bool.and_eq_true,beq_iff_eq] at both_
    rw [exact_of_eq p both_.1,exact_of_eq q both_.2]
    exact exact_value _
  cases op <;> first
    | exact both p q
    | exact either p q
    | exact different p q
    | exact high_product p q
    | exact unknown _
    | skip
  all_goals dsimp only; split <;> try exact unknown _
  case add.isTrue ok => exact added p q ok
  case sub.isTrue ok => exact subtracted p q ok
  case mul.isTrue ok => exact multiplied p q ok
  case shr.isTrue ok => exact shifted_right p q ok
  case shl.isTrue ok =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact shifted_left p q ok.1 ok.2

theorem divmod (p : Matches a x) (q : Matches b y) (positive : 0 < y) (quot : Bool) :
    Matches (divKnown quot a b) (if quot then x/y else x%y) := by
  unfold divKnown
  split
  · exact unknown _
  cases quot
  · exact remainder p q positive
  · exact quotient p q positive

theorem counted (side : BitEnd) (p : Matches a x) : Matches (countKnown side a) (side.count x) := by
  unfold countKnown
  split
  · rename_i eq
    rw [exact_of_eq p (beq_iff_eq.mp eq)]
    exact exact_value _
  · exact within UInt64.zero_le (side.count_le x)

theorem comparison (p : Matches a x) (q : Matches b y) (hit : compare? cmp a b = some take) : cmp.eval x y = take :=
  cmp.onIntervals_sound p.lower p.upper q.lower q.upper hit

theorem refine_ (p : Matches a x) (rel : IR.WordRelation) (edge : rel.holds x.toNat y.toNat) :
    Matches (a.refine rel y) x := by
  let lo := max a.low.toNat (rel.lowerBound y.toNat)
  let hi := min a.high.toNat (rel.upperBound y.toNat)
  have lower : lo ≤ x.toNat := Nat.max_le.mpr ⟨p.lower,rel.lower_sound edge⟩
  have upper : x.toNat ≤ hi := Nat.le_min.mpr ⟨p.upper,rel.upper_sound edge x.toNat_lt⟩
  have limit : hi < 2^64 := Nat.lt_of_le_of_lt (Nat.min_le_left ..) a.high.toNat_lt
  have hi_ : hi.toUInt64.toNat = hi := Nat.mod_eq_of_lt limit
  have lo_ : lo.toUInt64.toNat = lo := Nat.mod_eq_of_lt (by omega)
  have left_ : lo.toUInt64 ≤ x := by rw [UInt64.le_iff_toNat_le,lo_]; exact lower
  have right_ : x ≤ hi.toUInt64 := by rw [UInt64.le_iff_toNat_le,hi_]; exact upper
  unfold Known.refine
  change Matches (if hi < lo then a else if lo == hi then literal lo.toUInt64 else _) _
  split
  · exact p
  split
  · rename_i eq
    have same : x = lo.toUInt64 := by
      simp only [beq_iff_eq] at eq
      apply UInt64.toNat_inj.mp
      omega
    rw [same]; exact exact_value _
  refine ⟨left_,right_,?_,p.bits.set⟩
  intro i bound
  change bit (a.zeros ||| ~~~(through hi.toUInt64)) i = true at bound
  rw [bit_or,Bool.or_eq_true] at bound
  exact bound.elim (p.bits.clear i) (clear_upper right_)

theorem narrowed (h : Matches base x) (k : Matches other y) (r : IR.WordRelation)
    (edge : r.holds x.toNat y.toNat) : Matches (narrow base other r) x := by
  have lo : other.low.toNat ≤ y.toNat := k.lower
  have hi : y.toNat ≤ other.high.toNat := k.upper
  cases r
  case equal =>
    apply refine_
    · apply refine_ h
      simp only [IR.WordRelation.holds] at edge ⊢
      omega
    · simp only [IR.WordRelation.holds] at edge ⊢
      omega
  case different =>
    simp only [narrow]
    split
    · rename_i same
      rw [exact_of_eq k (beq_iff_eq.mp same)] at edge
      exact refine_ h _ edge
    · exact h
  all_goals
    apply refine_ h
    simp only [IR.WordRelation.holds] at edge ⊢
    omega

theorem onArm_matches [DecidableEq α] {l r arm : α} (left : Matches a x) (right : Matches b y)
    (chosen : Matches v z) (test : rel.holds x.toNat y.toNat)
    (useLeft : arm = l → z = x) (useRight : arm = r → z = y) :
    Matches (onArm rel l r arm a b v) z := by
  unfold onArm
  split
  next eq =>
    rw [useLeft eq]
    exact narrowed left right rel test
  split
  next eq =>
    rw [useRight eq]
    exact narrowed right left _ (IR.WordRelation.flip_sound test)
  exact chosen

end Vive.Core.SSA.WordFacts
