-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Domains
import ViveProofs.Arithmetic.Admission
import ViveProofs.Arithmetic.Representation

/-!
# VC-001 · Fixed integer operations

The arguments and results of `meaning` are mathematical integers. A failed
operation returns `none`. Checked arithmetic tests the declared interval,
and modular operations select the low bits at the destination width. The
count of a checked shift must be nonnegative and smaller than the width.
Signed division truncates toward zero and signed right shift rounds down.

`eval_eq` proves agreement with Core's executable evaluator for all integer
instructions, including both outcomes. Its premises describe representable
inputs and a destination domain that fits its storage. A literal operand
can be outside the destination interval while fitting the source width.
-/

namespace ViveProofs.Arithmetic
open Vive.Core

def checked (d : IntDomain) (n : Int) : Option Int :=
  if d.lo ≤ n ∧ n ≤ d.hi then some n else none

/-- The mathematical domain in the original checked arithmetic model. -/
def valueDomain (d : IntDomain) (valid : Representable d) : Domain :=
  ⟨d.lo, d.hi, valid.2.1⟩

theorem checked_model (d : IntDomain) (valid : Representable d) (n : Int) :
    checked d n = (valueDomain d valid).check n := rfl

/-- Semantics of a resolved fixed integer instruction on mathematical values. -/
def meaning (op : IntOp) (a b : Int) : Option Int :=
  let r := op.dst.rep
  let width : Int := op.src.bits
  match op.fn with
  | .set | .bits => some (represent r a)
  | .cast => checked op.dst a
  | .neg => checked op.dst (-a)
  | .add => checked op.dst (a + b)
  | .sub => checked op.dst (a - b)
  | .mul => checked op.dst (a * b)
  | .div => if b = 0 then none else checked op.dst (a.tdiv b)
  | .rem => if b = 0 then none else checked op.dst (a.tmod b)
  | .shiftL => if 0 ≤ b ∧ b < width then checked op.dst (a * 2 ^ b.toNat) else none
  | .shiftR => if 0 ≤ b ∧ b < width then checked op.dst (a / 2 ^ b.toNat) else none
  | .wrapAdd => some (represent r (a + b))
  | .wrapSub => some (represent r (a - b))
  | .wrapMul => some (represent r (a * b))
  | .shl => some (represent r (a * 2 ^ (b % width).toNat))
  | .shr => some (represent r (a / 2 ^ (b % width).toNat))
  | .band => some (represent r (Int.ofNat (pattern r a &&& pattern r b)))
  | .bor => some (represent r (Int.ofNat (pattern r a ||| pattern r b)))
  | .xor => some (represent r (Int.ofNat (pattern r a ^^^ pattern r b)))
  | .eq => some (if a = b then 1 else 0)
  | .lt => some (if a < b then 1 else 0)
  | .le => some (if a ≤ b then 1 else 0)

/-- Encoding a negative integer as a word cannot turn it into a legal count. -/
theorem shift_valid (r : IntRep) (n : Int) (h : InRange count n) :
    (intWord n).toNat < r.bits ↔ 0 ≤ n ∧ n < (r.bits : Int) := by
  rw [encode_nat]
  have width : r.bits ≤ 64 := by
    unfold IntRep.bits
    cases r.width <;> decide
  obtain ⟨sign,storage⟩ := count
  cases sign <;> cases storage <;>
    simp [InRange,IntRep.lower,IntRep.upper,IntRep.bits,IR.WordWidth.bits] at h <;> omega

/-- Every supported width divides the carrier modulus, so reducing a count
    modulo the width commutes with encoding, even for negative counts. -/
theorem shift_count (r : IntRep) (n : Int) :
    (intWord n).toNat % r.bits = (n % (r.bits : Int)).toNat := by
  have divides : (r.bits : Int) ∣ 2 ^ 64 := by
    unfold IntRep.bits
    cases r.width <;> decide
  have residue : (↑((intWord n).toNat % r.bits) : Int) = n % (r.bits : Int) := by
    rw [Int.ofNat_emod, encode_nat, Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),
        Int.emod_emod_of_dvd n divides]
  exact congrArg Int.toNat residue

private theorem checked_encoded (d : IntDomain) (valid : Representable d) (n : Int) :
    (checked d n).map intWord =
      if !d.contains n then none else some (intWord (represent d.rep n)) := by
  by_cases h : d.lo ≤ n ∧ n ≤ d.hi
  · have same := represent_id d.rep n ⟨Int.le_trans valid.1 h.1, Int.le_trans h.2 valid.2.2⟩
    simp [checked, IntDomain.contains, h, same]
  · have outside : n < d.lo ∨ d.hi < n := by omega
    simp [checked, IntDomain.contains, h, outside]

private theorem bool_range (r : IntRep) (p : Prop) [Decidable p] :
    InRange r (if p then 1 else 0) := by
  obtain ⟨signed, width⟩ := r
  split <;> cases signed <;> cases width <;> decide

private theorem represent_bool (r : IntRep) (p : Prop) [Decidable p] :
    represent r (if p then 1 else 0) = (if p then 1 else 0) :=
  represent_id r _ (bool_range r p)

/-- Checked and masked shifts interpret an independently typed count.
    Encoding a signed count preserves both refusal and its residue. -/
theorem shift_eval (op : IntOp) (a b : Int) (shift : op.fn.shifts) (dst : Representable op.dst)
    (ha : InRange op.src a) (hb : InRange count b) :
    op.eval (intWord a) (intWord b) = (meaning op a b).map intWord := by
  obtain ⟨fn,src,d⟩ := op
  have xa := decode_exact src a ha
  cases fn <;> try contradiction
  all_goals simp +decide [IntOp.eval,IntFn.checked,meaning,xa,decode_encode,shift_count]
  case shiftL | shiftR =>
    have valid := shift_valid src b hb
    by_cases legal : 0 ≤ b ∧ b < (src.bits : Int)
    · have small := Nat.not_le_of_gt (valid.mpr legal)
      simp [legal, small, Int.emod_eq_of_lt legal.1 legal.2, checked_encoded d dst]
    · have large : src.bits ≤ (intWord b).toNat := Nat.le_of_not_gt (mt valid.mp legal)
      simp [legal, large]

/-- Exact correspondence including refusal and the encoded result on success. -/
theorem eval_eq (op : IntOp) (a b : Int) (dst : Representable op.dst)
    (ha : InRange op.src a) (hb : InRange op.rightRep b) :
    op.eval (intWord a) (intWord b) = (meaning op a b).map intWord := by
  by_cases shift : op.fn.shifts
  · exact shift_eval op a b shift dst ha hb
  rw [IntOp.rightRep,if_neg shift] at hb
  obtain ⟨fn, src, d⟩ := op
  have xa := decode_exact src a ha
  have xb := decode_exact src b hb
  cases fn <;>
    simp +decide [IntOp.eval, IntFn.checked, meaning, xa, xb, decode_encode,
      checked_encoded d dst, represent_bool, shift_count,
      -UInt64.toNat_and, -UInt64.toNat_or, -UInt64.toNat_xor]
  all_goals first
    | contradiction
    | exact congrArg intWord (represent_and d.rep a b)
    | exact congrArg intWord (represent_or d.rep a b)
    | exact congrArg intWord (represent_xor d.rep a b)
    | by_cases zero : b = 0 <;> simp [zero, checked_encoded d dst]

private theorem checked_contains (dst : Representable d) (ok : checked d n = some x) :
    d.contains x := by
  obtain ⟨fits, rfl⟩ := (check_accepts_iff (valueDomain d dst) n x).mp ok
  simpa [IntDomain.contains, Domain.Contains, valueDomain] using fits

theorem range_of_contains (dst : Representable d) (fits : d.contains x) : InRange d.rep x := by
  simp only [IntDomain.contains, Bool.and_eq_true, decide_eq_true_eq] at fits
  exact ⟨Int.le_trans dst.1 fits.1, Int.le_trans fits.2 dst.2.2⟩

private theorem checked_contains_result (dst : Representable op.dst)
    (guarded : op.fn.checked) (ok : meaning op a b = some n) : op.dst.contains n := by
  obtain ⟨fn, src, d⟩ := op
  cases fn <;> simp [IntFn.checked] at guarded <;> simp only [meaning] at ok
  all_goals first
    | exact checked_contains dst ok
    | split at ok <;> first | exact checked_contains dst ok | contradiction

theorem meaning_range (dst : Representable op.dst) (ok : meaning op a b = some n) :
    InRange op.dst.rep n := by
  by_cases guard : op.fn.checked
  · exact range_of_contains dst (checked_contains_result dst guard ok)
  obtain ⟨fn, src, d⟩ := op
  cases fn <;> simp [IntFn.checked] at guard <;> simp only [meaning, Option.some.injEq] at ok <;>
    subst n <;> first | exact represent_range .. | exact bool_range ..

/-- A typed result also satisfies the destination's refinement. Direct assignment
    takes an operand in that interval. Other total operations require a full domain. -/
theorem meaning_contains (dst : Representable op.dst)
    (typing : op.fn.checked ∨ op.fn == .set ∨ op.dst.unrestricted)
    (assignment : op.fn == .set → op.dst.contains a)
    (ok : meaning op a b = some n) : op.dst.contains n := by
  rcases typing with guard | assign | full
  · exact checked_contains_result dst guard ok
  · have fits := assignment assign
    obtain ⟨fn, src, d⟩ := op
    cases fn <;> simp +decide at assign
    simp [meaning, represent_id d.rep a (range_of_contains dst fits)] at ok
    subst n
    exact fits
  · have fits := meaning_range dst ok
    have domain : op.dst = IntDomain.full op.dst.rep := by simpa [IntDomain.unrestricted] using full
    rw [domain]
    simpa [IntDomain.contains, IntDomain.full, InRange] using fits

/-- Decoding the result recovers the mathematical value, including signed results. -/
theorem eval_decoded (op : IntOp) (a b : Int) (dst : Representable op.dst)
    (ha : InRange op.src a) (hb : InRange op.rightRep b) :
    (op.eval (intWord a) (intWord b)).map op.dst.rep.decode = meaning op a b := by
  rw [eval_eq op a b dst ha hb]
  cases h : meaning op a b with
  | none => rfl
  | some n => simp [decode_exact op.dst.rep n (meaning_range dst h)]

/-- The original checked addition, subtraction and multiplication model
    computes the decoded outcomes of Core fixed integer evaluation. -/
theorem eval_model (d : IntDomain) (valid : Representable d)
    (ha : InRange d.rep a) (hb : InRange d.rep b) :
    let run := fun fn => (IntOp.eval ⟨fn, d.rep, d⟩ (intWord a) (intWord b)).map d.rep.decode
    let model := valueDomain d valid
    run .add = checkedAdd model a b ∧ run .sub = checkedSub model a b ∧
      run .mul = checkedMul model a b :=
  ⟨eval_decoded ⟨.add, d.rep, d⟩ a b valid ha hb,
   eval_decoded ⟨.sub, d.rep, d⟩ a b valid ha hb,
   eval_decoded ⟨.mul, d.rep, d⟩ a b valid ha hb⟩

end ViveProofs.Arithmetic
