-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Slots
import Vive.Core.CopyBytes.Fields

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference
private theorem inserted {l : ByteLayout} {x : UInt64} (byte : UInt8) (i : Nat) (h : i < l.bytes) (ok : x ≤ l.maxValue) :
    (x ||| (byte.toUInt64 <<< (l.shiftAt i).toUInt64)) ≤ l.maxValue := by
  have extent : l.maxValue.toNat+1 = 2^(8*l.bytes) := by cases l <;> decide
  have within : 8 + l.shiftAt i ≤ 8*l.bytes := by unfold ByteLayout.shiftAt; split <;> omega
  have minor : (l.shiftAt i).toUInt64.toNat % 64 ≤ l.shiftAt i := Nat.le_trans (Nat.mod_le ..) (Nat.mod_le ..)
  have shifted : (byte.toUInt64 <<< (l.shiftAt i).toUInt64).toNat < 2^(8*l.bytes) := by
    rw [UInt64.toNat_shiftLeft,UInt8.toNat_toUInt64,Nat.shiftLeft_eq]
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    let n := (l.shiftAt i).toUInt64.toNat % 64
    calc
      byte.toNat * 2^n < 2^8 * 2^n := Nat.mul_lt_mul_of_pos_right byte.toNat_lt (Nat.two_pow_pos _)
      _ = 2^(8+n) := (Nat.pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [UInt64.le_iff_toNat_le] at ok ⊢
  rw [UInt64.toNat_or]
  have sum := Nat.or_lt_two_pow (x := x.toNat) (by omega) shifted
  omega

private theorem collect {f : Nat → UInt64 → Result (ForInStep UInt64)} (done : forIn (xs : List Nat) start f = .ok result)
    (base : start ≤ cap) (each : ∀ i ∈ xs, ∀ s move, s ≤ cap → f i s = .ok move → ∃ out, move = .yield out ∧ out ≤ cap) :
    result ≤ cap := by
  induction xs generalizing start with
  | nil => cases done; exact base
  | cons i is ih =>
    rw [List.forIn_cons] at done
    obtain ⟨_,head,rest⟩ := Result.bind_ok done
    obtain ⟨next,rfl,ok⟩ := each i (.head _) _ _ base head
    exact ih rest ok (fun j m => each j (.tail _ m))

theorem octet_bound (raw : runOp policy s m (.octetLoad dst src a l) = .ok out)
    (ok : out.ok) (hit : Has out.slots dst x) : x ≤ l.maxValue := by
  obtain ⟨source,_,run⟩ := Result.bind_ok raw
  cases source <;> try contradiction
  obtain ⟨index,_,rest⟩ := Result.bind_ok run
  dsimp only at rest
  split at rest
  · cases rest; contradiction
  simp only [pure_bind] at rest
  obtain ⟨word,lanes,done⟩ := Result.bind_ok rest
  cases done
  rw [written hit]
  rw [Std.Range.forIn_eq_forIn_range'] at lanes
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range'] at lanes
  refine collect lanes UInt64.zero_le ?_
  intro i member val move fits got
  split at got <;> try contradiction
  cases got
  exact ⟨_,rfl,inserted _ _ (List.mem_range.mp member) fits⟩

theorem byte_bound (raw : runOp policy s m (.byteLoad dst src a l) = .ok out)
    (ok : out.ok) (hit : Has out.slots dst x) : x ≤ l.maxValue := by
  obtain ⟨view,_,run⟩ := Result.bind_ok raw
  obtain ⟨index,_,rest⟩ := Result.bind_ok run
  dsimp only at rest
  split at rest <;> cases rest
  · contradiction
  · rw [written hit]; exact CopyBytes.value_fits ..

end ViveProofs.Optimization.WordFacts.Physical
