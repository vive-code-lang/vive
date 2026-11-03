-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Bounds

namespace Vive.Core.Loops.Lanes

variable {input : Inputs} {w : UInt64} {v : Value} {values : Array UInt64} {ranges : WordRanges}

/-- A short signed representative of a modular Core word. -/
private def Within (word : UInt64) (radius : Nat) : Prop :=
  ∃ value : Int, value.natAbs ≤ radius ∧ word.toBitVec = BitVec.ofInt 64 value

private theorem Within.unsigned {x : UInt64} (h : x.toNat ≤ cap) : Within x cap := by
  refine ⟨x.toNat,by simpa using h,?_⟩
  simp [← UInt64.toNat_toBitVec]

private theorem Within.add (a : Within x cap) (b : Within y lim) : Within (x+y) (cap+lim) := by
  obtain ⟨i,hi,ex⟩ := a
  obtain ⟨j,hj,ey⟩ := b
  exact ⟨i+j,Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add hi hj),
    by rw [UInt64.toBitVec_add,ex,ey,BitVec.ofInt_add]⟩

private theorem Within.sub (a : Within x cap) (b : Within y lim) : Within (x-y) (cap+lim) := by
  obtain ⟨i,hi,ex⟩ := a
  obtain ⟨j,hj,ey⟩ := b
  exact ⟨i-j,Nat.le_trans (Int.natAbs_sub_le ..) (Nat.add_le_add hi hj),
    by rw [UInt64.toBitVec_sub,ex,ey,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.add_neg_eq_sub]⟩

private theorem Within.mul (a : Within x cap) (b : Within y lim) : Within (x*y) (cap*lim) := by
  obtain ⟨i,hi,ex⟩ := a
  obtain ⟨j,hj,ey⟩ := b
  exact ⟨i*j,by rw [Int.natAbs_mul]; exact Nat.mul_le_mul hi hj,
    by rw [UInt64.toBitVec_mul,ex,ey,BitVec.ofInt_mul]⟩

private theorem Within.shift (a : Within x cap) (k : UInt64) :
    Within (x <<< (k%64)) (cap * 2^(k.toNat%64)) := by
  let scale := 2^(k.toNat%64)
  have shift : x <<< (k%64) = x * scale.toUInt64 := by
    apply UInt64.toNat_inj.mp
    simp [scale,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,UInt64.toNat_mul,UInt64.toNat_ofNat',Nat.mul_mod]
  rw [shift]
  exact a.mul (Within.unsigned (by simp [UInt64.toNat_ofNat']; exact Nat.mod_le ..))

/-- The full-width Core arithmetic shift divides the signed representative
    toward negative infinity, then writes its two's-complement word. -/
private theorem signedShift64_bits (x k : UInt64) :
    (IR.WordWidth.u64.signedShift x k).toBitVec =
      BitVec.ofInt 64 (x.toBitVec.toInt / Int.ofNat (2^(k.toNat%64))) := by
  have full := Nat.mod_eq_of_lt x.toNat_lt
  have sign : (if x.toNat < 2^64/2 then Int.ofNat x.toNat else Int.ofNat x.toNat - Int.ofNat (2^64)) =
      x.toBitVec.toInt := by
    rw [BitVec.toInt_eq_toNat_cond,UInt64.toNat_toBitVec]
    split <;> split <;> simp_all <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [IR.WordWidth.signedShift,IR.WordWidth.bits,Id.run,pure,full,sign,
    UInt64.toNat_toBitVec,UInt64.toNat_ofNat',BitVec.toNat_ofInt]
  apply Nat.mod_eq_of_lt
  exact (Int.toNat_lt (Int.emod_nonneg _ (by decide : Int.ofNat (2^64) ≠ 0))).2
    (Int.emod_lt_of_pos _ (by decide : 0 < Int.ofNat (2^64)))

private theorem Within.signedShift64 (a : Within x cap) (fit : cap < 2^63) (k : UInt64) :
    Within (IR.WordWidth.u64.signedShift x k)
      (if k.toNat%64 == 0 then cap else cap / 2^(k.toNat%64) + 1) := by
  obtain ⟨z,small,encoded⟩ := a
  have signed : x.toBitVec.toInt = z := by
    rw [encoded,BitVec.toInt_ofInt_eq_self (by decide)]
    all_goals cases z <;> simp_all <;> omega
  let d := 2^(k.toNat%64)
  refine ⟨z / Int.ofNat d,?_,by simpa only [signed,d] using signedShift64_bits x k⟩
  by_cases zero : k.toNat%64 = 0
  · simpa [zero,d] using small
  · have positive : 0 < d := Nat.two_pow_pos _
    simp only [Int.ofNat_eq_coe]
    rw [Int.natAbs_ediv _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt positive))]
    have divBound : z.natAbs / d ≤ cap / d :=
      (Nat.le_div_iff_mul_le positive).2 (Nat.le_trans (Nat.div_mul_le_self ..) small)
    simp only [Int.natAbs_ofNat,beq_iff_eq,if_neg zero]
    split <;> exact Nat.add_le_add divBound (by decide)

private theorem Within.magnitude (a : Within x cap) : (wordMagnitude x).toNat ≤ cap := by
  obtain ⟨i,hi,eq⟩ := a
  have leLeft : (wordMagnitude x).toNat ≤ x.toNat := by
    unfold wordMagnitude
    split <;> simp only [UInt64.le_iff_toNat_le] at * <;> omega
  have leRight : (wordMagnitude x).toNat ≤ (0-x).toNat := by
    unfold wordMagnitude
    split <;> simp only [UInt64.le_iff_toNat_le] at * <;> omega
  cases i with
  | ofNat n =>
    have v := congrArg BitVec.toNat eq
    simp only [UInt64.toNat_toBitVec,BitVec.ofInt_natCast,BitVec.ofInt_ofNat,BitVec.toNat_ofNat] at v
    apply Nat.le_trans leLeft
    rw [v]
    exact Nat.le_trans (Nat.mod_le ..) hi
  | negSucc n =>
    have ne : (0-x).toBitVec = BitVec.ofInt 64 (Int.ofNat (n+1)) := by
      rw [UInt64.toBitVec_sub,UInt64.toBitVec_zero,BitVec.zero_sub,eq,← BitVec.ofInt_neg]
      rfl
    have v := congrArg BitVec.toNat ne
    simp only [UInt64.toNat_toBitVec,BitVec.ofInt_natCast,BitVec.ofInt_ofNat,BitVec.toNat_ofNat] at v
    apply Nat.le_trans leRight
    rw [v]
    exact Nat.le_trans (Nat.mod_le ..) hi

private theorem Within.signed32 (h : Within x cap) (fit : cap < 2^31) :
    (x.toBitVec.setWidth 32).signExtend 64 = x.toBitVec := by
  obtain ⟨z,small,eq⟩ := h
  have within : -2147483648 ≤ z ∧ z < 2147483648 := by
    cases z <;> simp_all <;> omega
  have low : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
    cases z <;> simp [BitVec.setWidth_not (by decide : 32 ≤ 64),
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  rw [eq,low]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

private def Valid (range : WordRange) (word : UInt64) : Prop :=
  word.toNat ≤ range.upper ∧ Within word range.radius

private theorem unsigned_valid (h : w.toNat ≤ upper) : Valid (.unsigned upper) w :=
  ⟨h,Within.unsigned h⟩

private theorem capped_valid (bound : w.toNat ≤ upper) (small : Within w radius) :
    Valid (.capped upper radius) w := by
  refine ⟨bound,?_⟩
  change Within w (min upper radius)
  by_cases useUpper : upper ≤ radius
  · rw [Nat.min_eq_left useUpper]; exact Within.unsigned bound
  · rw [Nat.min_eq_right (by omega)]; exact small

private structure Ranged (values : Array UInt64) (facts : Array WordRange) : Prop where
  size_eq : values.size = facts.size
  holds : ∀ (i : Nat) (w : UInt64), values[i]? = some w → Valid (facts[i]?.getD (.unsigned StoredWord.wordMax)) w

private theorem Ranged.push (old : Ranged values facts) (valid : Valid fact w) :
    Ranged (values.push w) (facts.push fact) := by
  constructor
  · simpa using old.size_eq
  · intro i word atIndex
    rw [Array.getElem?_push] at atIndex
    simp only [Array.getElem?_push,← old.size_eq]
    split at atIndex <;> rename_i eq
    · subst i; cases atIndex; simpa using valid
    · simpa [eq] using old.holds i word atIndex

private theorem Ranged.value (old : Ranged values facts) (v : Value)
    (got : v.eval? input values = some w) : Valid (v.range facts) w := by
  cases v with
  | literal x =>
    cases got
    exact ⟨Nat.le_refl _,w.toBitVec.toInt,Nat.le_refl _,BitVec.ofInt_toInt.symm⟩
  | input i => exact unsigned_valid (Nat.le_of_lt_succ w.toNat_lt)
  | term i => exact old.holds i w got

private theorem range_valid (old : Ranged values facts) (node : Term)
    (got : node.eval? input values = some w) (bound : w.toNat ≤ upper) :
    Valid (node.range facts upper) w := by
  cases node with
  | read | scalar | extent => exact unsigned_valid bound
  | magnitude x =>
    cases hx : x.eval? input values with
    | none => simp [Term.eval?,hx] at got
    | some a =>
      simp [Term.eval?,hx] at got; subst w
      apply unsigned_valid
      have small := (old.value x hx).2.magnitude
      omega
  | select test a b =>
    cases ht : test.eval? input values with
    | none => simp [Term.eval?,ht] at got
    | some t =>
      cases t <;> simp [Term.eval?,ht] at got
      · obtain ⟨i,h,eq⟩ := (old.value b got).2
        exact capped_valid bound ⟨i,Nat.le_trans h (Nat.le_max_right ..),eq⟩
      · obtain ⟨i,h,eq⟩ := (old.value a got).2
        exact capped_valid bound ⟨i,Nat.le_trans h (Nat.le_max_left ..),eq⟩
  | binary op a b =>
    cases ha : a.eval? input values with
    | none => simp [Term.eval?,ha] at got
    | some x =>
      cases hb : b.eval? input values with
      | none => simp [Term.eval?,ha,hb] at got
      | some y =>
        simp [Term.eval?,ha,hb] at got; subst w
        have left := (old.value a ha).2
        have right := (old.value b hb).2
        cases op <;> try exact unsigned_valid bound
        case add => exact capped_valid bound (left.add right)
        case sub => exact capped_valid bound (left.sub right)
        case mul => exact capped_valid bound (left.mul right)
        case shl =>
          cases b with
          | literal k =>
            cases hb
            exact capped_valid bound (left.shift y)
          | input | term => exact unsigned_valid bound
        case ashr width =>
          cases width <;> try exact unsigned_valid bound
          cases b with
          | literal k =>
            cases hb
            by_cases fit : (a.range facts).radius < 2^63
            · simpa only [Term.range,if_pos fit] using capped_valid bound (left.signedShift64 fit y)
            · simpa only [Term.range,if_neg fit] using unsigned_valid bound
          | input | term => exact unsigned_valid bound

private theorem fold_ranges (nodes : List Term) (bounded : Bounded values ranges.bounds)
    (ranged : Ranged values ranges.facts)
    (observed : nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) values = some out) :
    Ranged out (nodes.foldl WordRanges.push ranges).facts := by
  induction nodes generalizing values ranges with
  | nil => cases observed; exact ranged
  | cons term rest ih =>
    cases got : term.eval? input values with
    | none => simp [List.foldlM,got] at observed
    | some w =>
      have cap := term.bound_of_eval bounded got
      apply ih (bounded.push cap) (ranged.push (range_valid ranged term got cap))
      simpa [List.foldlM,got] using observed

private theorem Body.ranges_valid (body : Body) (got : body.values? input = some values)
    (observed : v.eval? input values = some w) : Valid (v.range body.wordRanges.facts) w := by
  rw [Body.values?,← Array.foldlM_toList] at got
  rw [Body.wordRanges,← Array.foldl_toList]
  have all := fold_ranges (ranges := {}) body.terms.toList ⟨rfl,by simp⟩ ⟨rfl,by simp⟩ got
  exact all.value v observed

theorem Plan.wordCap_sound (plan : Plan p) (got : plan.body.values? input = some values)
    (observed : v.eval? input values = some w) : w.toNat ≤ plan.wordCap v := by
  simpa [Plan.wordCap,plan.ranges_eq] using (plan.body.ranges_valid got observed).1

/-- The low 32 bits recover every full word for which the selected lane body
    uses signed narrowing, including negative wrapping differences. -/
theorem Plan.signed32_sound (plan : Plan p) (got : plan.body.values? input = some values)
    (observed : v.eval? input values = some w) (narrow : plan.signed32 v) :
    (w.toBitVec.setWidth 32).signExtend 64 = w.toBitVec := by
  apply (plan.body.ranges_valid got observed).2.signed32
  simpa [Plan.signed32,plan.ranges_eq] using narrow

end Vive.Core.Loops.Lanes
