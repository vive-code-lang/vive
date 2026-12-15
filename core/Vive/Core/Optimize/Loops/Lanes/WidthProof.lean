-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body
import Vive.Core.Optimize.Loops.Lanes.TermBounds
import Vive.Core.IR.Comparison.Proof

namespace Vive.Core.Loops.Lanes

variable {input : Inputs} {w : UInt64} {v : Value} {values : Array UInt64}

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

private theorem Within.subUnsigned (a : x.toNat ≤ cap) (b : y.toNat ≤ lim) :
    Within (x-y) (max cap lim) := by
  refine ⟨(x.toNat : Int) - y.toNat,by omega,?_⟩
  rw [UInt64.toBitVec_sub,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.add_neg_eq_sub]
  simp [← UInt64.toNat_toBitVec]

private theorem Within.intersect (a : Within x cap) (b : Within x lim) : Within x (min cap lim) := by
  by_cases h : cap ≤ lim
  · rwa [Nat.min_eq_left h]
  · rwa [Nat.min_eq_right (by omega)]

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

private def Fits (word : UInt64) (diameter : Nat) : Prop :=
  ∃ value : Int, WordRange.zigzag value ≤ diameter ∧ word.toBitVec = BitVec.ofInt 64 value

private theorem Fits.radius (h : Fits x diameter) : Within x ((diameter+1)/2) := by
  obtain ⟨z,small,eq⟩ := h
  refine ⟨z,?_,eq⟩
  cases z <;> simp [WordRange.zigzag] at * <;> omega

private theorem Within.fits (h : Within x radius) : Fits x (2*radius) := by
  obtain ⟨z,small,eq⟩ := h
  refine ⟨z,?_,eq⟩
  cases z <;> simp [WordRange.zigzag] at * <;> omega

/-- Core decodes the low bits as signed before shifting and re-encoding. -/
private theorem signedShift_bits (width : IR.WordWidth) (x k : UInt64) :
    (width.signedShift x k).toBitVec =
      BitVec.ofInt 64 ((x.toBitVec.setWidth width.bits).toInt >>> (k.toNat % width.bits)) := by
  have sign : (let m := 2 ^ width.bits; let v := x.toNat % m
      if v < m/2 then Int.ofNat v else Int.ofNat v - Int.ofNat m) =
      (x.toBitVec.setWidth width.bits).toInt := by
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,UInt64.toNat_toBitVec]
    have even : 2 ^ width.bits % 2 = 0 := by cases width <;> decide
    dsimp
    split <;> split <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [IR.WordWidth.signedShift,Id.run,pure,sign,Int.shiftRight_eq_div_pow,
    UInt64.toNat_toBitVec,UInt64.toNat_ofNat',BitVec.toNat_ofInt]
  apply Nat.mod_eq_of_lt
  exact (Int.toNat_lt (Int.emod_nonneg _ (by decide : Int.ofNat (2^64) ≠ 0))).2
    (Int.emod_lt_of_pos _ (by decide : 0 < Int.ofNat (2^64)))

section
open IEEE

private theorem signed_input32 (x : UInt64) (fit : x.toNat < 2^32) :
    ((IR.WordWidth.u32.signedShift x 0).toBitVec.toInt) =
      (x.toNat : Int) - (x.toNat >>> 31) * (2^32 : Nat) := by
  have low : (x.toBitVec.setWidth 32).toInt =
      (x.toNat : Int) - (x.toNat >>> 31) * (2^32 : Nat) := by
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
      Nat.mod_eq_of_lt fit,Nat.shiftRight_eq_div_pow]
    split <;> omega
  rw [signedShift_bits]
  change (BitVec.ofInt 64 ((x.toBitVec.setWidth 32).toInt >>> 0)).toInt = _
  rw [Int.shiftRight_zero, low,Nat.shiftRight_eq_div_pow]
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

/-- Testing the high bit selects the unsigned magnitude even at the minimum signed word. -/
theorem sign_magnitude (x : UInt64) :
    ((x >>> 63) &&& (1 : UInt64)) = (x >>> 63) ∧
    (if x >>> 63 = 0 then x else 0 - x) = wordMagnitude x := by
  have fit := UInt64.toNat_lt x
  have hi : (x >>> 63).toNat = x.toNat / 2^63 := by
    rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have opp : (0 - x).toNat = (2^64 - x.toNat) % 2^64 := by rw [UInt64.toNat_sub]; rfl
  have z : (0:UInt64).toNat = 0 := rfl
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    change _ &&& 1 = _
    rw [Nat.and_one_is_mod]
    omega
  · simp only [wordMagnitude,← UInt64.toNat_inj,UInt64.le_iff_toNat_le]
    split <;> split <;> omega

/-- If the word sign-extends 32 bits, both candidates for its magnitude can be compared at that width. -/
theorem magnitude_low32 (x : UInt64) (sx : (x.toBitVec.setWidth 32).signExtend 64 = x.toBitVec) :
    (wordMagnitude x).toNat = min (x.toNat % 2^32) ((0-x).toNat % 2^32) := by
  have fit := UInt64.toNat_lt x
  have sign := congrArg BitVec.toInt sx
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)] at sign
  simp only [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,UInt64.toNat_toBitVec] at sign
  have small : x.toNat < 2^31 ∨ 2^64 - 2^31 ≤ x.toNat := by
    split at sign <;> split at sign <;> omega
  have opp : (0 - x).toNat = (2^64 - x.toNat) % 2^64 := by rw [UInt64.toNat_sub]; rfl
  rw [wordMagnitude]
  split <;> simp_all only [UInt64.le_iff_toNat_le] <;> omega

private def mag32 (x : UInt64) :=
  min x.toNat (((0 - x) &&& UInt64.ofNat (2^32 - 1)).toNat)

/-- The low-word magnitude followed by a sign toggle rounds like a signed cast. -/
theorem signed_cast (p : Precision) (x : UInt64) (fit : x.toNat < 2^32) :
    let positive := ofWord p (UInt64.ofNat (mag32 x))
    fromInt32? p true (IR.WordWidth.u32.signedShift x 0) =
      some (if 2^31 ≤ x.toNat then negate p positive else positive) := by
  let z : Int := (x.toNat : Int) - (x.toNat >>> 31) * (2^32 : Nat)
  have h : z ≥ -(2^31) ∧ z < 2^31 ∧ mag32 x = z.natAbs := by
    exact carrier_magnitude x 32 (Or.inr (Or.inr rfl)) fit
  have admitted : fitsInt32 true z = true := by simp [fitsInt32]; omega
  have neg : z < 0 ↔ 2^31 ≤ x.toNat := by
    simp only [z, Nat.shiftRight_eq_div_pow]; omega
  have small : mag32 x < 2^64 := by simp only [mag32]; omega
  dsimp only
  have e : (IR.WordWidth.u32.signedShift x 0).toBitVec.toInt = z := signed_input32 x fit
  simp only [fromInt32?,e,admitted,ofWord,UInt64.toNat_ofNat',Nat.mod_eq_of_lt small]
  rw [h.2.2]
  by_cases sign : 2^31 ≤ x.toNat
  · simp [guard,neg.mpr sign,sign,pack_negative]
  · have nw : ¬ z < 0 := fun h => sign (neg.mp h)
    simp [guard,nw,sign]

/-- An independent use of the magnitude remains nonnegative. -/
theorem positive_cast (p : Precision) (x : UInt64) (fit : x.toNat < 2^32) :
    (fromInt32? p true (IR.WordWidth.u32.signedShift x 0)).map
      (fun w => w.toNat &&& (2^(p.width-1) - 1)) =
      some ((ofWord p (UInt64.ofNat (mag32 x))).toNat) := by
  rw [signed_cast p x fit]
  let m := UInt64.ofNat (mag32 x)
  have small : m.toNat < 2^32 := by
    simp only [m,UInt64.toNat_ofNat',mag32]
    omega
  have limit := ofWord_upper p m (bits:=32) (by decide) small
  have below : p.integerLimit 32 < 2^(p.width-1) := by cases p <;> decide
  have cap : (ofWord p (UInt64.ofNat (mag32 x))).toNat < 2^(p.width-1) := by
    exact Nat.lt_of_le_of_lt limit below
  have mask : 2^(p.width-1) % 2^p.width = 2^(p.width-1) := by cases p <;> decide
  split <;> simp [negate,mask, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,Nat.mod_eq_of_lt cap]

end

/-- The signed interpretation chooses a representative of minimum magnitude. -/
private theorem Fits.low (a : Fits x cap) (width : IR.WordWidth) :
    WordRange.zigzag (x.toBitVec.setWidth width.bits).toInt ≤ min cap (2^width.bits-1) := by
  obtain ⟨z,small,encoded⟩ := a
  have repr (n : Int) : (WordRange.zigzag n : Int) = if n < 0 then -(2*n+1) else 2*n := by
    cases n <;> simp [WordRange.zigzag] <;> omega
  have before := repr z
  have after := repr (x.toBitVec.setWidth width.bits).toInt
  rw [encoded,BitVec.toInt_setWidth,BitVec.toNat_ofInt] at after ⊢
  cases width <;> simp [IR.WordWidth.bits,Int.bmod] at after ⊢ <;> omega

private theorem Fits.signedShift (a : Fits x cap) (width : IR.WordWidth) (k : UInt64)
    (s : Nat) (hs : s ≤ k.toNat % width.bits) :
    Fits (width.signedShift x k) (WordRange.shiftDiameter (min cap (2^width.bits-1)) s) := by
  let r := min cap (2^width.bits-1)
  let d := 2*2^s
  rw [WordRange.shiftDiameter,Nat.shiftLeft_eq]
  change Fits _ (2*(r/d) + if r%d == 0 then 0 else 1)
  have pos : 0 < d := by dsimp [d]; have := Nat.two_pow_pos s; omega
  have bound (n : Nat) : (n >>> (k.toNat % width.bits))*d ≤ 2*n := by
    dsimp [d]
    rw [Nat.mul_left_comm,Nat.shiftRight_eq_div_pow]
    exact Nat.mul_le_mul_left 2 (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hs)) (Nat.div_mul_le_self ..))
  refine ⟨_,?_,signedShift_bits width x k⟩
  have small := a.low width
  change _ ≤ r at small
  generalize hz : (x.toBitVec.setWidth width.bits).toInt = z at *
  cases z with
  | ofNat n =>
    change 2*n ≤ r at small
    change 2*(n >>> _) ≤ _
    have := (Nat.le_div_iff_mul_le pos).2 (Nat.le_trans (bound n) small)
    omega
  | negSucc n =>
    change 2*n+1 ≤ r at small
    change 2*(n >>> _)+1 ≤ _
    have lt := Nat.lt_of_le_of_lt (bound n) small
    have := (Nat.le_div_iff_mul_le pos).2 (Nat.le_of_lt lt)
    by_cases zero : r%d = 0
    · have prod := Nat.mod_add_div r d
      rw [Nat.mul_comm] at prod
      have lt' : (n >>> (k.toNat % width.bits)) * d < r/d*d := by omega
      have := Nat.lt_of_mul_lt_mul_right lt'
      omega
    · simp only [beq_iff_eq,if_neg zero]
      omega

private theorem Fits.signed32 (h : Fits x cap) (fit : cap < 2^32) :
    (x.toBitVec.setWidth 32).signExtend 64 = x.toBitVec := by
  obtain ⟨z,small,eq⟩ := h
  have within : -2147483648 ≤ z ∧ z < 2147483648 := by
    cases z <;> simp_all [WordRange.zigzag] <;> omega
  have low : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
    cases z <;> simp [BitVec.setWidth_not (by decide : 32 ≤ 64),
      BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  rw [eq,low]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
    BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]

private def Valid (range : WordRange) (word : UInt64) : Prop :=
  word.toNat ≤ range.upper ∧ Fits word range.diameter

private theorem Valid.windows (h : Valid r x) (bound : r.diameter / 2 < UInt32.size) :
    x.toNat ≤ r.diameter / 2 ∨ 2^64 ≤ x.toNat + r.negativeRadius := by
  change r.diameter / 2 < 2^32 at bound
  obtain ⟨upper,z,small,eq⟩ := h
  have e := congrArg BitVec.toNat eq
  simp only [UInt64.toNat_toBitVec,BitVec.toNat_ofInt] at e
  cases z <;> simp [WordRange.zigzag] at small
  · left; simp at e; omega
  · right; simp at e; unfold WordRange.negativeRadius WordRange.radius; split <;> omega

private theorem compareWindows (cmp : IR.Cmp) (x y : UInt64) (p n q m : Nat)
    (hx : x.toNat ≤ p ∨ 2^64 ≤ x.toNat+n) (hy : y.toNat ≤ q ∨ 2^64 ≤ y.toNat+m)
    (ha : p + m < UInt32.size) (hb : q + n < UInt32.size) :
    cmp.eval (x.toUInt32.toUInt64) (y.toUInt32.toUInt64) = cmp.eval x y := by
  change p + m < 2^32 at ha
  change q + n < 2^32 at hb
  have lx := x.toNat_lt
  have ly := y.toNat_lt
  apply Bool.eq_iff_iff.mpr
  cases cmp <;> simp only [IR.Cmp.eval, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, decide_eq_true_eq, beq_iff_eq,
    ← UInt64.toNat_inj, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32] <;> omega

private theorem unsigned_valid (h : w.toNat ≤ upper) : Valid (.unsigned upper) w :=
  ⟨h,(Within.unsigned h).fits⟩

private theorem capped_valid (bound : w.toNat ≤ upper) (small : Fits w diameter) :
    Valid (.capped upper diameter) w := by
  refine ⟨bound,?_⟩
  change Fits w (min (2*upper) diameter)
  by_cases useUpper : 2*upper ≤ diameter
  · rw [Nat.min_eq_left useUpper]; exact (Within.unsigned bound).fits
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
  | input i => exact unsigned_valid (StoredWord.word_le_max w)
  | term i => exact old.holds i w got

private theorem range_valid (old : Ranged values facts) (node : Term)
    (got : node.eval? input values = some w) (bound : w.toNat ≤ upper) :
    Valid (node.range facts upper) w := by
  cases node with
  | trunc p kind x =>
    cases kind
    case i32 =>
      obtain ⟨z,fit,eq⟩ := Term.trunc_result got
      change -(2^31) ≤ z ∧ z < 2^31 at fit
      apply capped_valid bound
      refine ⟨z,?_,eq⟩
      cases z <;> simp_all [WordRange.zigzag] <;> omega
    all_goals exact unsigned_valid bound
  | read | gather | imageRead | scalar | extent | zeros | fromInt32 => exact unsigned_valid bound
  | magnitude x =>
    cases hx : x.eval? input values with
    | none => simp [Term.eval?,hx] at got
    | some a =>
      simp [Term.eval?,hx] at got; subst w
      apply unsigned_valid
      have small := (old.value x hx).2.radius.magnitude
      unfold WordRange.radius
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
        case add => exact capped_valid bound (left.radius.add right.radius).fits
        case sub =>
          exact capped_valid bound ((left.radius.sub right.radius).intersect
            (Within.subUnsigned (old.value a ha).1 (old.value b hb).1)).fits
        case mul => exact capped_valid bound (left.radius.mul right.radius).fits
        case shl =>
          cases b with
          | literal k =>
            cases hb
            simp only [Term.range,Nat.shiftLeft_eq]
            exact capped_valid bound (left.radius.shift y).fits
          | input | term => exact unsigned_valid bound
        case ashr width =>
          simp only [Term.range,Nat.shiftLeft_eq,Nat.one_mul]
          apply capped_valid bound (left.signedShift width y (b.minShift width) ?_)
          cases b <;> simp_all [Value.minShift,Value.eval?]

private def recordCap (bounds : StoredWord.Bounds) (node : Term) :=
  StoredWord.encode (node.upperBound bounds)

/-- Appending facts for more terms preserves every index already solved. -/
private theorem fold_preserves (nodes : List Term) (step : Array α → Term → α)
    (facts : Array α) (i : Nat) (present : i < facts.size) :
    (nodes.foldl (fun old t => old.push (step old t)) facts)[i]? = facts[i]? := by
  induction nodes generalizing facts with
  | nil => rfl
  | cons term rest ih =>
    rw [List.foldl_cons, ih _ (by simp; omega)]
    simp [Array.getElem?_push,Nat.ne_of_lt present]

private theorem fold_ranges (nodes rest : List Term) (bounded : Bounded values bounds)
    (ranged : Ranged values facts)
    (observed : nodes.foldlM (fun vs t => (t.eval? input vs).map vs.push) values = some out) :
    let caps := (nodes ++ rest).foldl (fun old t => old.push (recordCap old t)) bounds
    Ranged out (nodes.foldl (fun old t => old.push (t.rangeAt caps old)) facts) := by
  induction nodes generalizing values bounds facts with
  | nil => cases observed; exact ranged
  | cons term tail ih =>
    cases got : term.eval? input values with
    | none => simp [List.foldlM,got] at observed
    | some w =>
      let next := bounds.push (recordCap bounds term)
      let caps := (tail ++ rest).foldl (fun old t => old.push (recordCap old t)) next
      have valid : Bounded (values.push w) next := bounded.push (term.bound_of_eval bounded got)
      have cap : w.toNat ≤ StoredWord.argBound caps (.reg facts.size) := by
        have fits := valid.holds values.size w (by simp)
        rw [← ranged.size_eq]
        simp only [StoredWord.argBound,caps]
        rw [fold_preserves (tail ++ rest) recordCap next values.size (by simp [next,bounded.size_eq])]
        exact fits
      apply ih valid (ranged.push (range_valid ranged term got cap))
      simpa [List.foldlM,got] using observed

private theorem Body.ranges_valid (body : Body) {initial : Body}
    (got : initial.values? input = some values) (observed : v.eval? input values = some w)
    (before : initial.terms.toList <+: body.terms.toList) :
    Valid (v.range body.wordRanges.facts) w := by
  obtain ⟨rest,eq⟩ := before
  rw [Body.values?,← Array.foldlM_toList] at got
  have all := fold_ranges (bounds := #[]) (facts := #[]) initial.terms.toList rest ⟨rfl,by simp⟩ ⟨rfl,by simp⟩ got
  have caps : (initial.terms.toList ++ rest).foldl (fun old t => old.push (recordCap old t)) #[] = body.upperBounds := by
    rw [eq,Body.upperBounds_eq,←Array.foldl_toList]; rfl
  rw [caps] at all
  simp only [Body.wordRanges,Array.size_empty]
  rw [← Array.foldl_toList,← eq,List.foldl_append]
  have old := all.value v observed
  cases v with
  | literal _ | input _ => exact old
  | term i =>
    obtain ⟨present,_⟩ := Array.getElem?_eq_some_iff.mp observed
    rw [all.size_eq] at present
    simpa only [Value.range, fold_preserves rest (Term.rangeAt body.upperBounds) _ i present] using old

/-- Additional unsigned bounds have no effect on the existing signed facts. -/
private theorem range_prefix (xs : List Term) (facts : Array WordRange) (caps more : StoredWord.Bounds)
    (same : ∀ i < facts.size + xs.length, more[i]? = caps[i]?) :
    xs.foldl (fun old t => old.push (t.rangeAt more old)) facts =
      xs.foldl (fun old t => old.push (t.rangeAt caps old)) facts := by
  induction xs generalizing facts with
  | nil => rfl
  | cons t xs ih =>
    have atHead := same facts.size (by simp)
    have step : t.rangeAt more facts = t.rangeAt caps facts := by
      simp [Term.rangeAt,StoredWord.argBound,atHead]
    rw [List.foldl_cons,List.foldl_cons,step]
    apply ih
    intro i hi
    apply same
    simp only [Array.size_push,List.length_cons] at *
    omega

/-- Resuming the signed facts at a bounded prefix gives the same
    operand ranges as interpreting the entire extended term graph. -/
theorem Body.wordRanges_append (body joined : Body) (next : Array Term)
    (extend : joined.terms = body.terms ++ next) :
    joined.wordRanges joined.upperBounds body.wordRanges = joined.wordRanges := by
  have caps : joined.upperBounds =
      next.toList.foldl (fun bs t => bs.push (recordCap bs t)) body.upperBounds := by
    rw [Body.upperBounds_eq, extend,Array.foldl_append,Body.upperBounds_eq,←Array.foldl_toList]
    rfl
  have size : body.upperBounds.size = body.terms.size := by
    rw [Body.upperBounds_eq,←Array.foldl_toList,fold_push_size]
    simp
  have old : body.wordRanges joined.upperBounds = body.wordRanges := by
    simp only [Body.wordRanges,Array.size_empty]
    congr 1
    rw [←Array.foldl_toList,←Array.foldl_toList]
    apply range_prefix
    intro i hit
    rw [caps]
    apply fold_preserves
    simpa [size] using hit
  rw [← old]
  unfold Body.wordRanges
  rw [extend]
  congr 1
  exact fold_push_resume body.terms next (Term.rangeAt joined.upperBounds)

/-- Sign-extending a field in a dword agrees with the original word shifts. -/
theorem shift_field (w : UInt64) (k : Nat) (lo : 32 ≤ k) (hi : k < 64) :
    IR.WordWidth.u64.signedShift (w <<< k.toUInt64) k.toUInt64 =
    IR.WordWidth.u32.signedShift (w <<< (k-32).toUInt64) (k-32).toUInt64 := by
  have fac : 2^k = 2^(k-32) * 2^32 := by rw [←Nat.pow_add]; congr 1; omega
  have norm : (w.toNat * 2^k) % 2^64 = ((w.toNat * 2^(k-32)) % 2^32) * 2^32 := by
    rw [fac,←Nat.mul_assoc,show 2^64=2^32 * 2^32 by decide,Nat.mul_mod_mul_right]
  simp only [IR.WordWidth.signedShift, IR.WordWidth.bits,Id.run,pure,UInt64.toNat_shiftLeft,UInt64.toNat_ofNat',Nat.shiftLeft_eq]
  simp only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show k - 32 < 2^64 by omega), Nat.mod_eq_of_lt (show k - 32 < 64 by omega),
    Nat.mod_eq_of_lt (show k - 32 < 32 by omega), Nat.mod_mod,
    Nat.mod_mod_of_dvd _ (show 2^32 ∣ 2^64 by decide)]
  rw [norm]
  have scale (v : Nat) :
      (if v * 2^32 < 2^64/2 then Int.ofNat (v*2^32) else Int.ofNat (v*2^32) - Int.ofNat (2^64)) =
      (if v < 2^32/2 then Int.ofNat v else Int.ofNat v - Int.ofNat (2^32)) * (2^32 : Int) := by
    simp only [Int.ofNat_eq_coe]
    split <;> split <;> omega
  rw [scale, fac, show Int.ofNat (2^(k-32)*2^32) = Int.ofNat (2^(k-32)) * (2^32 : Int) by simp,
    Int.mul_ediv_mul_of_pos_left _ _ (show (0:Int)<2^32 by decide)]

/-- Typed bitcasts select the low field and restore its canonical signed value. -/
theorem low_field (x : UInt64) (width : IR.WordWidth) (small : width.bits ≤ 32) :
    IR.WordWidth.u32.signedShift (x <<< (32-width.bits).toUInt64) (32-width.bits).toUInt64 =
    width.signedShift x 0 := by
  have byte := Nat.mul_mod_mul_right 16777216 x.toNat 256
  have half := Nat.mul_mod_mul_right 65536 x.toNat 65536
  have ibyte := congrArg Int.ofNat byte
  have ihalf := congrArg Int.ofNat half
  cases width <;>
    simp [IR.WordWidth.bits,IR.WordWidth.signedShift,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,Int.ofNat_eq_coe] at * <;>
    simp only [byte,half,ibyte,ihalf,Id.run] <;>
    split <;> split <;> congr 2 <;> omega

/-- The fitted lane consumes the mathematical integer of the original wide
    conversion, including sign-extended negatives and unsigned high bits.
    Floating conversion receives the same operand in every rounding mode. -/
theorem Body.integer32_operand {wide narrow : Bool} (body : Body)
    (got : body.values? input = some values)
    (observed : v.eval? input values = some w)
    (pick : v.integer32? body.wordRanges wide = some narrow) :
    (if narrow then IEEE.Ambient.IntKind.i32 else .u32).operand? w =
      some ((if wide then IEEE.Ambient.IntKind.i64 else .u64).integer w) := by
  let r := v.range body.wordRanges.facts
  have valid : Valid r w := body.ranges_valid got observed List.prefix_rfl
  simp only [Value.integer32?,Value.wordRep] at pick
  by_cases h : r.upper < UInt32.size
  · have small : w.toNat < 2^32 := Nat.lt_of_le_of_lt valid.1 h
    have eq : w.toBitVec.toInt = (w.toNat : Int) := by
      simp [BitVec.toInt,UInt64.toNat_toBitVec]; omega
    have fit : IEEE.Ambient.IntKind.u32.contains (w.toNat : Int) := by
      change 0 ≤ (w.toNat : Int) ∧ (w.toNat : Int) < 2^32
      omega
    dsimp only [r] at h
    simp only [h,↓reduceIte,Option.some.injEq] at pick
    subst narrow
    cases wide <;> simp [IEEE.Ambient.IntKind.operand?,IEEE.Ambient.IntKind.integer,IEEE.Ambient.IntKind.signed,eq,fit]
  · by_cases sign : r.signed32
    · have cap : r.diameter < 2^32 := by simpa [WordRange.signed32] using sign
      have fit : IEEE.Ambient.IntKind.i32.contains w.toBitVec.toInt := by
        rw [←valid.2.signed32 cap, BitVec.toInt_signExtend_of_le (by decide : 32 ≤ 64)]
        exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
      dsimp only [r] at h sign
      cases wide
      · simp [h,sign] at pick
      · simp [h,sign] at pick
        subst narrow
        simp [IEEE.Ambient.IntKind.operand?,IEEE.Ambient.IntKind.integer,IEEE.Ambient.IntKind.signed,fit]
    · dsimp only [r] at h sign
      simp [h,sign] at pick


theorem Plan.wordCap_sound (plan : Plan p) (got : plan.body.values? input = some values)
    (observed : v.eval? input values = some w) : w.toNat ≤ plan.wordCap v := by
  simpa [Plan.wordCap,plan.ranges_eq] using (plan.body.ranges_valid got observed List.prefix_rfl).1

/-- A decided branch depends only on the two enclosing intervals. -/
theorem Test.decideWith_sound (t : Test) {upper : Value → Nat}
    (left : ∀ {w}, t.left.eval? input values = some w → w.toNat ≤ upper t.left)
    (right : ∀ {w}, t.right.eval? input values = some w → w.toNat ≤ upper t.right)
    (evaluated : t.eval? input values = some b) (hit : t.decideWith? upper = some taken) :
    b = taken := by
  have lo {w : UInt64} (v : Value) (seen : v.eval? input values = some w) : v.literal?.getD 0 ≤ w := by
    cases v
    · simp only [Value.eval?,Option.some.injEq] at seen
      cases seen; exact UInt64.le_rfl
    all_goals exact UInt64.zero_le
  simp only [pure,Test.eval?,Test.decideWith?,bind,Option.bind_eq_some,Option.some.injEq] at hit evaluated
  obtain ⟨x,hx,y,hy,rfl⟩ := evaluated
  obtain ⟨v,cmp,rfl⟩ := hit
  rw [t.cmp.onIntervals_sound (lo _ hx) (StoredWord.le_ceiling (left hx))
      (lo _ hy) (StoredWord.le_ceiling (right hy)) cmp]

theorem Plan.decideTest_sound (plan : Plan p) (got : plan.body.values? input = some values)
    {t : Test} (evaluated : t.eval? input values = some b) (hit : plan.decideTest? t = some taken) :
    b = taken :=
  t.decideWith_sound (plan.wordCap_sound got) (plan.wordCap_sound got) evaluated hit

/-- The original comparison and its low-word projection agree, even when
    the following lane terms have yet to run. -/
theorem Plan.compare32_sound (plan : Plan p) (initial : Body)
    (before : initial.terms.toList <+: plan.body.terms.toList)
    (t : Test) (got : initial.values? input = some values)
    (a : t.left.eval? input values = some x) (b : t.right.eval? input values = some y)
    (narrow : plan.ranges.get.compare32 t) :
    t.cmp.eval (x.toUInt32.toUInt64) (y.toUInt32.toUInt64) = t.cmp.eval x y := by
  have u := plan.body.ranges_valid got a before
  have v := plan.body.ranges_valid got b before
  simp only [WordRanges.compare32,plan.ranges_eq,Bool.and_eq_true,decide_eq_true_eq] at narrow
  obtain ⟨l,r⟩ := narrow
  exact compareWindows t.cmp x y _ _ _ _ (u.windows (by omega)) (v.windows (by omega)) l r

/-- The low 32 bits recover every full word for which the selected lane body
    uses signed narrowing, including negative wrapping differences. -/
theorem Plan.signed32_sound (plan : Plan p) (got : plan.body.values? input = some values)
    (observed : v.eval? input values = some w) (narrow : plan.signed32 v) :
    (w.toBitVec.setWidth 32).signExtend 64 = w.toBitVec := by
  apply (plan.body.ranges_valid got observed List.prefix_rfl).2.signed32
  simpa [Plan.signed32,WordRange.signed32,plan.ranges_eq] using narrow

/-- A conversion's operand is available before the conversion runs. Later
    terms may refuse, but extending the range table preserves each entry. -/
theorem Plan.fitsInt32_sound (plan : Plan p) (initial : Body)
    (before : initial.terms.toList <+: plan.body.terms.toList)
    (got : initial.values? input = some values)
    (observed : v.eval? input values = some w) (fits : plan.fitsInt32 signed v) :
    (IEEE.fromInt32? precision signed w).isSome := by
  have valid := plan.body.ranges_valid got observed before
  rw [← plan.ranges_eq] at valid
  cases signed
  · have limit : plan.wordCap v < UInt32.size := by simpa [Plan.fitsInt32] using fits
    rw [IEEE.fromInt32_unsigned _ _ (Nat.lt_of_le_of_lt valid.1 limit)]
    rfl
  · have extended := valid.2.signed32 (by simpa [Plan.fitsInt32,Plan.signed32,WordRange.signed32] using fits)
    rw [IEEE.fromInt32_signed _ _ (IEEE.signed32_offset_of_extended w extended)]
    rfl

end Vive.Core.Loops.Lanes
