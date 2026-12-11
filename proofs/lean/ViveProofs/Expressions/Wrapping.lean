-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Evaluation
import ViveProofs.Arithmetic.Word.Evaluation
import Vive.Surface.IntegerConstant
import Vive.Compiler.Correspondence.Lexical.Scalar

/-!
# Fixed-width wrapping in value expressions

The constant evaluator uses words and the lexical reader builds a tree of
word operations. Both compute the fixed integer step from VC-001. The
left operand fits its representation. The right operand may use its
own signedness and width when it supplies a shift count.
-/
namespace ViveProofs.Expressions.Wrapping
open Vive.Core Vive.Core.IR ViveProofs.Arithmetic

/-! Word encoding commutes with modular arithmetic and count reduction. -/

private theorem carried (n : Int) : ((intWord n).toNat : Int) = n % 2^64 := by
  rw [encode_nat,Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

private theorem word_add (a b : Int) : intWord a + intWord b = intWord (a+b) := by
  rw [← UInt64.toNat_inj,← Int.ofNat_inj,UInt64.toNat_add,Int.ofNat_emod,Int.natCast_add,Int.natCast_pow,
    carried,carried,carried]
  exact (Int.add_emod _ _ _).symm

private theorem word_sub (a b : Int) : intWord a - intWord b = intWord (a-b) := by
  rw [← UInt64.toNat_inj,UInt64.toNat_sub,encode_nat,encode_nat,encode_nat]
  omega

private theorem word_mul (a b : Int) : intWord a * intWord b = intWord (a*b) := by
  rw [← UInt64.toNat_inj,← Int.ofNat_inj,UInt64.toNat_mul,Int.ofNat_emod,Int.natCast_mul,Int.natCast_pow,
    carried,carried,carried]
  exact (Int.mul_emod _ _ _).symm

private theorem word_left (a : Int) (y : UInt64) : intWord a <<< y = intWord (a*2^(y.toNat%64)) := by
  rw [← UInt64.toNat_inj,← Int.ofNat_inj,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,Int.ofNat_emod,
    Int.natCast_mul,Int.natCast_pow,Int.natCast_pow,carried,carried]
  change (a % 2^64 * 2^(y.toNat%64)) % 2^64 = (a*2^(y.toNat%64))%2^64
  rw [Int.mul_emod (a % 2^64),Int.mul_emod a,Int.emod_emod]

private theorem mask_bits (r : IntRep) (b : UInt64) :
    (b &&& (r.bits-1).toUInt64).toNat = b.toNat % r.bits := by
  rw [UInt64.toNat_and]
  rcases r with ⟨s,w⟩
  cases w
  · exact Nat.and_two_pow_sub_one_eq_mod _ 3
  · exact Nat.and_two_pow_sub_one_eq_mod _ 4
  · exact Nat.and_two_pow_sub_one_eq_mod _ 5
  · exact Nat.and_two_pow_sub_one_eq_mod _ 6

private theorem count_lt (r : IntRep) (n : Nat) : n % r.bits < 64 := by
  rcases r with ⟨s,w⟩
  cases w <;> simp [IntRep.bits,WordWidth.bits] <;> omega

private theorem masked_count (r : IntRep) (b : Int) :
    ((intWord b) &&& (r.bits-1).toUInt64).toNat % 64 = (b % (r.bits : Int)).toNat := by
  rw [mask_bits,Nat.mod_eq_of_lt (count_lt r _),shift_count]

/-! Truncation and sign extension give the representation of the low bits. -/

private theorem signed_shift (w : WordWidth) (x y : UInt64) :
    (IR.Bin.ashr w).eval x y = intWord ((IntRep.mk true w).decode x / 2^(y.toNat % w.bits)) := by
  rw [← UInt64.toNat_inj,Word.eval_eq,encode_nat,decode_eq]
  rfl

private theorem unsigned_mask (w : WordWidth) (x : UInt64) :
    let r := IntRep.mk false w
    x &&& r.upper.toNat.toUInt64 = intWord (r.decode x) := by
  dsimp only
  have mask : (IntRep.mk false w).upper.toNat.toUInt64.toNat = 2^w.bits-1 := by cases w <;> rfl
  rw [← UInt64.toNat_inj,UInt64.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod,encode_nat,decode_eq]
  have valid := x.toNat_lt
  cases w <;> simp [represent,IntRep.bits,WordWidth.bits] <;> omega

private theorem full_word (s : Bool) (x : UInt64) :
    intWord ((IntRep.mk s .u64).decode x) = x := by
  rw [← UInt64.toNat_inj,encode_nat,decode_eq]
  have fits := x.toNat_lt
  cases s <;> simp [represent,IntRep.bits,WordWidth.bits] <;> omega

@[local simp] private theorem full_width (w : WordWidth) : (w == .u64) = true ↔ w = .u64 := by
  cases w <;> decide

private def normalized (r : IntRep) (x : UInt64) : UInt64 :=
  if r.width == .u64 then x
  else if r.signed then (IR.Bin.ashr r.width).eval x 0
  else x &&& r.upper.toNat.toUInt64

private theorem normalized_eq (r : IntRep) (x : UInt64) : normalized r x = intWord (r.decode x) := by
  rcases r with ⟨s,w⟩
  unfold normalized
  by_cases full : w = .u64
  · simp [full,full_word]
  · cases s
    · simpa [full] using unsigned_mask w x
    · simp [full,signed_shift]

private theorem normalized_word (r : IntRep) (a : Int) :
    normalized r (intWord a) = intWord (represent r a) := by
  rw [normalized_eq,decode_encode]
private def count (r : IntRep) (b : UInt64) : UInt64 :=
  if r.width == .u64 then b else b &&& (r.bits-1).toUInt64

private theorem count_eq (r : IntRep) (b : Int) :
    (count r (intWord b)).toNat % 64 = (b % (r.bits : Int)).toNat := by
  by_cases h : r.width = .u64
  · rw [← shift_count]
    simp [count,h,IntRep.bits,WordWidth.bits]
  · simpa [count,h] using masked_count r b

private theorem word_right (a : Int) (lo : 0 ≤ a) (hi : a < 2^64) (y : UInt64) :
    intWord a >>> y = intWord (a / 2^(y.toNat % 64)) := by
  have pos : (0 : Int) < 2^(y.toNat % 64) := Int.pow_pos (by decide)
  have first := Int.ediv_nonneg lo (Int.le_of_lt pos)
  have last := Int.lt_of_le_of_lt (Int.ediv_le_self (2^(y.toNat % 64)) lo) hi
  rw [← UInt64.toNat_inj,← Int.ofNat_inj,UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,
    Int.ofNat_ediv,Int.natCast_pow,carried,carried,Int.emod_eq_of_lt lo hi,Int.emod_eq_of_lt first last]
  rfl

private theorem shifted_range (r : IntRep) (a : Int) (ok : InRange r a) (k : Nat) : InRange r (a / 2^k) := by
  have bounds : r.lower ≤ 0 ∧ 0 ≤ r.upper := by
    rcases r with ⟨s,w⟩
    cases s <;> cases w <;> decide
  have pos : 0 < (2 : Int)^k := Int.pow_pos (by decide)
  have lower := Int.mul_nonpos_of_nonpos_of_nonneg bounds.1 (show 0 ≤ (2 : Int)^k-1 by omega)
  have upper := Int.mul_nonneg bounds.2 (show 0 ≤ (2 : Int)^k-1 by omega)
  rw [Int.mul_sub,Int.mul_one] at lower upper
  unfold InRange at ok
  exact ⟨Int.le_ediv_of_mul_le pos (by omega),Int.ediv_le_of_le_mul pos (by omega)⟩

private theorem left_mod (r : IntRep) (b : Int) :
    (intWord b % r.bits.toUInt64).toNat % 64 = (b % (r.bits : Int)).toNat := by
  have bits : r.bits.toUInt64.toNat = r.bits := by
    rcases r with ⟨s,w⟩
    cases w <;> rfl
  rw [UInt64.toNat_mod,bits,Nat.mod_eq_of_lt (count_lt r _),shift_count]

open Vive.Surface (IntegerOp Token)

/-- Interpret the fixed Core opcode selected by a Surface operator. -/
def model (r : IntRep) (op : IntegerOp) (a b : Int) : Option Int :=
  (IntFn.parse? op.fixedOpcode).bind fun f => Arithmetic.meaning ⟨f,r,.full r⟩ a b

/-- Closed wrapping expressions fold to the mathematical fixed-width result. -/
theorem folded (path : String) (symbol : Token) (r : IntRep) (op : IntegerOp) (a b : Int)
    (parsed : IntegerOp.parse? symbol.text = some op) (wraps : op.wraps) (ha : InRange r a) :
    (Vive.Surface.IntegerConstant.evaluate path symbol a b r.signed r.width).toOption = model r op a b := by
  simp only [Vive.Surface.IntegerConstant.evaluate,parsed]
  cases op <;> simp only [IntegerOp.wraps,Bool.false_eq_true] at wraps
  case wrapAdd =>
    change some (r.decode (intWord a + intWord b)) = some (represent r (a+b))
    rw [word_add,decode_encode]
  case wrapSub =>
    change some (r.decode (intWord a - intWord b)) = some (represent r (a-b))
    rw [word_sub,decode_encode]
  case wrapMul =>
    change some (r.decode (intWord a * intWord b)) = some (represent r (a*b))
    rw [word_mul,decode_encode]
  case wrapShiftL =>
    change some (r.decode (intWord a <<< (intWord b % r.bits.toUInt64))) =
      some (represent r (a * 2^(b % (r.bits : Int)).toNat))
    rw [word_left,left_mod,decode_encode]
  case wrapShiftR =>
    change some (r.decode (intWord a) / 2^((intWord b).toNat % r.bits)) =
      some (represent r (a / 2^(b % (r.bits : Int)).toNat))
    rw [shift_count,decode_exact r a ha,represent_id _ _ (shifted_range r a ha _)]
/-! Successful operand evaluations preserve their complete request histories. -/

open Vive.Compiler.Correspondence.Lexical (Scalar Scope Computation Packet Event)

variable {lhs rhs t : Scalar} {vars : Scope} {x y : UInt64} {aLog bLog : List Event}

private theorem asWord (h : (t.value vars).Run aLog (some [x])) :
    (t.value vars).asWord.Run aLog (some x) := by
  simpa [Computation.asWord,Packet.one] using
    h.bind (k := fun ws => Computation.done (ws.bind Packet.one)) .done

private theorem lit (x : UInt64) : ((Scalar.lit x).value vars).Run [] (some [x]) := by
  rw [Scalar.value]
  exact .done

private theorem bin (op : IR.Bin) (left : (lhs.value vars).Run aLog (some [x]))
    (right : (rhs.value vars).Run bLog (some [y])) :
    ((Scalar.wordOp op lhs rhs).value vars).Run (aLog ++ bLog) (some [op.eval x y]) := by
  rw [Scalar.value]
  apply (asWord left).bind
  change ((rhs.value vars).asWord.thenSome _).Run bLog _
  unfold Computation.thenSome
  rw [← List.append_nil bLog]
  exact (asWord right).bind .done

private theorem binLit (op : IR.Bin) (value : UInt64) (first : (lhs.value vars).Run aLog (some [x])) :
    ((Scalar.wordOp op lhs (.lit value)).value vars).Run aLog (some [op.eval x value]) := by
  simpa using bin op first (lit value)

open Vive.Compiler.Correspondence.Lexical.Scalar (lowBits maskedCount)

private theorem read_lowBits (r : IntRep) (h : (t.value vars).Run aLog (some [x])) :
    ((lowBits r t).value vars).Run aLog (some [normalized r x]) := by
  unfold lowBits normalized
  split
  · exact h
  split <;> exact binLit _ _ h

private theorem read_maskedCount (r : IntRep) (h : (t.value vars).Run aLog (some [y])) :
    ((maskedCount r t).value vars).Run aLog (some [count r y]) := by
  unfold maskedCount count
  split
  · exact h
  · exact binLit _ _ h

private theorem word_mod (y : UInt64) : (y % 64).toNat % 64 = y.toNat % 64 := by simp

/-- The lexical reader handles every signed and narrow wrapping operator.
    Both operands may request calls. Their histories appear in source order. -/
theorem lexical (r : IntRep) (op : IntegerOp) (a b : Int) (wraps : op.wraps) (ha : InRange r a)
    (fixed : r.signed ∨ r.width ≠ .u64)
    (first : (lhs.value vars).Run aLog (some [intWord a]))
    (last : (rhs.value vars).Run bLog (some [intWord b])) :
    ∃ t, Scalar.fixedWrap? r op lhs rhs = some t ∧
      (t.value vars).Run (aLog ++ bLog) ((model r op a b).map (fun n => [intWord n])) := by
  have old : ¬ (!r.signed && r.width == .u64) := by
    simp only [Bool.and_eq_true,Bool.not_eq_true,full_width]
    rcases fixed with yes | limited <;> simp [*]
  simp only [Scalar.fixedWrap?,wraps,Bool.not_true,Bool.false_or,if_neg old]
  cases op <;> simp only [IntegerOp.wraps,Bool.false_eq_true] at wraps
  · refine ⟨lowBits r (.wordOp .add lhs rhs),rfl,?_⟩
    have h := read_lowBits r (bin .add first last)
    rw [IR.Bin.eval,word_add,normalized_word] at h
    exact h
  · refine ⟨lowBits r (.wordOp .sub lhs rhs),rfl,?_⟩
    have h := read_lowBits r (bin .sub first last)
    rw [IR.Bin.eval,word_sub,normalized_word] at h
    exact h
  · refine ⟨lowBits r (.wordOp .mul lhs rhs),rfl,?_⟩
    have h := read_lowBits r (bin .mul first last)
    rw [IR.Bin.eval,word_mul,normalized_word] at h
    exact h
  · refine ⟨lowBits r (.wordOp .shl lhs (maskedCount r rhs)),rfl,?_⟩
    have h := read_lowBits r (bin .shl first (read_maskedCount r last))
    rw [IR.Bin.eval,word_left,word_mod,count_eq,normalized_word] at h
    exact h
  · have within : represent r (a / 2^(b % (r.bits : Int)).toNat) = a / 2^(b % (r.bits : Int)).toNat :=
      represent_id _ _ (shifted_range _ _ ha _)
    by_cases sign : r.signed
    · refine ⟨.wordOp (.ashr r.width) lhs rhs,by simp [sign],?_⟩
      have h := bin (.ashr r.width) first last
      have same : IntRep.mk true r.width = r := by cases r; cases sign; rfl
      rw [signed_shift,same,decode_exact _ _ ha,show r.width.bits = r.bits from rfl,
        shift_count,← within] at h
      exact h
    · refine ⟨.wordOp .shr (lowBits r lhs) (maskedCount r rhs),by simp [lowBits,maskedCount,sign],?_⟩
      have bounds : 0 ≤ a ∧ a < 2^64 := by
        obtain ⟨s,w⟩ := r
        cases s <;> cases w <;>
          simp [InRange,IntRep.lower,IntRep.upper,IntRep.bits,WordWidth.bits] at sign ha <;> omega
      have h := bin .shr (read_lowBits r first) (read_maskedCount r last)
      rw [normalized_eq,decode_exact _ _ ha,IR.Bin.eval,word_right _ bounds.1 bounds.2,
        word_mod,count_eq,← within] at h
      exact h
end ViveProofs.Expressions.Wrapping
