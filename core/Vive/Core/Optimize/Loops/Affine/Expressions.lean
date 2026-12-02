-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Domain

namespace Vive.Core.Loops.Affine

private def total (coord : Nat → Nat) : List Term → Nat
  | [] => 0
  | t :: ts => t.scale * (coord t.axis / t.divisor) + total coord ts

private theorem evaluate (a : Index) : a.eval coord origin =
    (a.base.map origin).getD 0 + a.offset + total coord a.terms := by
  unfold Index.eval
  generalize (a.base.map origin).getD 0 + a.offset = n
  induction a.terms generalizing n with
  | nil => simp [total]
  | cons t ts ih => simp [List.foldl_cons,ih,total,Nat.add_assoc]

private theorem added (h : Term.add? t us = some vs) :
    total coord vs = t.scale * (coord t.axis / t.divisor) + total coord us := by
  induction us generalizing vs with
  | nil => cases h; rfl
  | cons u us ih =>
    unfold Term.add? at h
    split at h
    · cases h; rfl
    · split at h
      · split at h <;> try contradiction
        rename_i axis divisor
        cases h
        simp [total,Nat.add_mul,beq_iff_eq.mp axis,beq_iff_eq.mp divisor]; omega
      · obtain ⟨rs,read,rfl⟩ := Option.map_eq_some'.mp h
        simp [total,ih read]; omega

private theorem combined (ts : List Term)
    (h : ts.foldlM (fun us t => t.add? us) us = some vs) :
    total coord vs = total coord ts + total coord us := by
  induction ts generalizing us with
  | nil => cases h; simp [total]
  | cons t ts ih =>
    obtain ⟨rs,first,last⟩ := Option.bind_eq_some.mp h
    rw [ih last,added first,total]; omega

theorem Index.add_eval (h : Index.add? a b = some c) :
    Index.eval c coord origin = a.eval coord origin + b.eval coord origin := by
  obtain ⟨_,compatible,tail⟩ := Option.bind_eq_some.mp h
  obtain ⟨ts,hit,ret⟩ := Option.bind_eq_some.mp tail
  cases ret
  rw [evaluate,evaluate,evaluate,combined _ hit]
  cases ha : a.base <;> cases hb : b.base <;> simp [ha,hb,Option.orElse,guard] at * <;> omega

private theorem total_mul (ts : List Term) :
    total coord (ts.map fun t => {t with scale := t.scale*k}) = total coord ts * k := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih => simp [total,ih,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm k]

theorem Index.scale_eval (h : Index.scale? a k = some c) :
    Index.eval c coord origin = a.eval coord origin * k := by
  unfold Index.scale? at h
  split at h
  · rename_i zero
    cases h; simp [Index.eval,beq_iff_eq.mp zero]
  · simp only [pure_bind] at h
    obtain ⟨_,compatible,ret⟩ := Option.bind_eq_some.mp h
    cases ret
    rw [evaluate,evaluate,total_mul]
    cases ha : a.base <;> simp [ha,guard] at compatible
    · simp [ha,Nat.add_mul]
    · simp [ha,compatible]


theorem Index.const_eval (h : Index.constant? a = some k) : a.eval coord origin = k := by
  simp [constant?] at h
  simp [Index.eval,h.1.1,h.1.2,h.2]

theorem Index.divide_eval {coord : Nat → Nat} (limit : ∀ i, coord i < 2^64)
    (h : Index.divideAxis? a d = some c) :
    a.eval coord origin < 2^64 ∧ c.eval coord origin = a.eval coord origin / d := by
  obtain ⟨_,allowed,tail⟩ := Option.bind_eq_some.mp h
  simp [guard] at allowed
  split at tail <;> try contradiction
  rename_i t term
  obtain ⟨_,unit,ret⟩ := Option.bind_eq_some.mp tail
  cases ret
  simp [guard] at unit
  simp [Index.eval,allowed.1,allowed.2,term,unit,Nat.div_div_eq_div_mul]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (limit _)

theorem Index.binary_eval {coord : Nat → Nat} (limit : ∀ i, coord i < 2^64)
    (h : Index.binary? op a b = some c) :
    op.eval (a.eval coord origin).toUInt64 (b.eval coord origin).toUInt64 =
      (c.eval coord origin).toUInt64 := by
  cases ha : a.constant? <;> cases hb : b.constant?
  case some.some x y =>
    simp [binary?,ha,hb] at h
    rw [const_eval ha,const_eval hb,← h]
    simp [Index.eval]
  all_goals cases op <;> simp [binary?,ha,hb] at h <;> try contradiction
  all_goals simp only [Nat.toUInt64]
  all_goals first
  | rw [add_eval h,UInt64.ofNat_add]; rfl
  | rw [scale_eval h,const_eval ha,UInt64.ofNat_mul]; exact UInt64.mul_comm ..
  | rw [scale_eval h,const_eval hb,UInt64.ofNat_mul]; rfl
  | skip
  case none.some.shl =>
    rw [scale_eval h,const_eval hb, ← UInt64.toNat_inj]
    simp [IR.Bin.eval,UInt64.toNat_shiftLeft,UInt64.toNat_mod,Nat.mod_mod,Nat.shiftLeft_eq,UInt64.toNat_ofNat, Nat.mod_mul_mod]
  case none.some.shr =>
    have d := divide_eval (origin := origin) limit h
    rw [d.2,const_eval hb, ← UInt64.toNat_inj]
    simp [IR.Bin.eval,UInt64.toNat_shiftRight,UInt64.toNat_mod,Nat.mod_mod,Nat.shiftRight_eq_div_pow,UInt64.toNat_ofNat, Nat.mod_eq_of_lt d.1]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) d.1)).symm

end Vive.Core.Loops.Affine
