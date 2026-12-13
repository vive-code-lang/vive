-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Typed
import Vive.Compiler.Correspondence.Conversion.Actions

/-! A full-width cast preserves every input bit on success. The symbolic
guard tests the declared interval after decoding the original signedness. -/
namespace ViveProofs.Arithmetic.Conversion
open Vive.Core
open Vive.Compiler.Correspondence.Lexical
open Vive.Compiler.Correspondence.Conversion (castTest wordOrder?)

private theorem offset (x lo hi : Int) (low : hi - 2^64 < x) (high : x < lo + 2^64)
    (order : lo ≤ hi) (width : hi < lo + 2^64) :
    (intWord x - intWord lo).toNat ≤ (intWord (hi-lo)).toNat ↔ lo ≤ x ∧ x ≤ hi := by
  rw [UInt64.toNat_sub, encode_nat,encode_nat,encode_nat]
  omega

private theorem full_bits (signed : Bool) (x : UInt64) : intWord ((IntRep.mk signed .u64).decode x) = x := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat,decode_eq]
  have h := x.toNat_lt
  cases signed <;> simp [represent,IntRep.bits,IR.WordWidth.bits] <;> omega

private theorem castTest_exact (fit : InRange r n) (h : x.eval v = intWord n) :
    (castTest r d x).holds v ↔ d.lo ≤ n ∧ n ≤ d.hi := by
  have bounds : r.upper < r.lower + 2^64 := by
    obtain ⟨s,w⟩ := r
    cases s <;> cases w <;> decide
  obtain ⟨a,b⟩ := fit
  simp only [castTest]
  split
  · change (0:Nat) = 1 ↔ _
    omega
  · change (x.eval v - intWord (max r.lower d.lo)).toNat ≤ (intWord (min r.upper d.hi-max r.lower d.lo)).toNat ↔ _
    rw [h,offset _ _ _ (by omega) (by omega) (by omega) (by omega)]
    omega

theorem cast_branch (src : IntRep) (valid : Representable d) (full : src.width = .u64) (x : Term) :
    (IntOp.mk .cast src d).eval (x.eval v) 0 = if (castTest src d x).holds v then some (x.eval v) else none := by
  let n := src.decode (x.eval v)
  have fit : InRange src n := by unfold n; rw [decode_eq]; exact represent_range ..
  have bits : intWord n = x.eval v := by
    obtain ⟨s,w⟩ := src
    cases full
    exact full_bits s _
  have zero : InRange src 0 := by
    obtain ⟨s,w⟩ := src
    cases full; cases s <;> decide
  have run := eval_eq (IntOp.mk .cast src d) n 0 valid fit zero
  change (IntOp.mk .cast src d).eval (intWord n) 0 = (checked d n).map intWord at run
  rw [bits] at run
  rw [run]
  simp [checked,castTest_exact fit bits.symm]
  split <;> simp [bits]

theorem bits_wide (src : IntRep) (d : IntDomain) (left : src.width = .u64) (right : d.rep.width = .u64) :
    (IntOp.mk .bits src d).eval w 0 = some w := by
  change some (intWord (d.rep.decode (intWord (src.decode w)))) = some w
  generalize d.rep = r at right ⊢
  obtain ⟨s,t⟩ := src
  obtain ⟨s',t'⟩ := r
  cases left; cases right
  rw [full_bits,full_bits]

theorem order_value (op : IntOp) {cmp : IR.Cmp} (order : wordOrder? op = some cmp) (x y : UInt64) :
    op.dst = .word ∧ op.eval x y = some (if cmp.eval x y then 1 else 0) := by
  obtain ⟨fn,src,dst⟩ := op
  unfold wordOrder? at order
  split at order <;> try contradiction
  rename_i reps
  obtain ⟨rfl,rfl⟩ := reps
  refine ⟨rfl,?_⟩
  have valid : Representable .word := by unfold Representable; decide
  have h := eval_eq (IntOp.mk fn IntDomain.word.rep .word) x.toNat y.toNat valid (count_word x).1
    (by rw [IntOp.rightRep];split <;> exact (count_word y).1)
  rw [(count_word x).2,(count_word y).2] at h
  have same : (x.toNat:Int) = y.toNat ↔ x = y := by
    change Int.ofNat _ = Int.ofNat _ ↔ _
    simp only [Int.ofNat.injEq,UInt64.toNat_inj]
  cases fn <;> try contradiction
  all_goals cases Option.some.inj order
  all_goals
    rw [h]
    simp [meaning,IR.Cmp.eval,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,same]
    split <;> rfl

end ViveProofs.Arithmetic.Conversion
