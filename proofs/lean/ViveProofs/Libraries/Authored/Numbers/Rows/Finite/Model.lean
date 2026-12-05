-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Numbers.Rows.Memory

/-! A width mismatch leaves memory unchanged. With matching widths the
    worker stores every raw rounded field, then tests the largest magnitude. -/
namespace ViveProofs.Libraries.Authored.Numbers.Rows.Finite
open Vive.Core Reference Reference.Library
open Arithmetic.BFloat16

def magnitude (x : UInt64) := (low32 x).toNat % 2^31
def raw (x : UInt64) := nearest (low32 x).toNat % 2^16
def finite (x : UInt64) := (source (low32 x)).exponent < 255 ∧ (fields (narrow (low32 x))).exponent < 255
def limit := 0x7f7f8000

theorem raw_fits (x : UInt64) : (raw x).toUInt64 ≤ ByteLayout.u16le.maxValue := by
  have h : raw x < 2^16 := Nat.mod_lt _ (by decide)
  rw [ByteIO.Field.range,UInt64.toNat_ofNat_of_lt' (by omega : raw x < 2^64)]
  exact h

theorem raw_eq_narrow (h : finite x) : raw x = narrowWord x := by
  have regular : ¬nan32 (low32 x) := fun hn => by have := h.1; have := hn.1; omega
  rw [narrowWord,narrow,if_neg regular]
  rfl

variable (r : Windows)
def mag (i : Nat) := magnitude (r.number .narrow i)
theorem mag_lt (i : Nat) : mag r i < 2^31 := Nat.mod_lt _ (Nat.two_pow_pos _)
def largest : Nat → Nat
  | 0 => 0
  | i+1 => max (largest i) (mag r i)
theorem bounded (k : Nat) : largest r k < 2^31 := by
  induction k with
  | zero => exact Nat.two_pow_pos _
  | succ i ih => exact Nat.max_lt.mpr ⟨ih,mag_lt r i⟩
theorem below (k : Nat) : largest r k < limit ↔ ∀ i < k, finite (r.number .narrow i) := by
  induction k with
  | zero => simp [largest,limit]
  | succ k ih =>
    rw [largest,Nat.max_lt,ih]
    have last : mag r k < limit ↔ finite (r.number .narrow k) := finite_limit _
    rw [last]
    constructor
    · rintro ⟨prev,current⟩ i hit
      by_cases end_ : i=k
      · exact end_ ▸ current
      · exact prev i (by omega)
    · exact fun h => ⟨fun i hit => h i (by omega),h k (by omega)⟩

def value (i : Nat) := (raw (r.number .narrow i)).toUInt64
def image := r.writes .narrow (value r)
def final := if r.ready .narrow then image r (r.count .narrow) else r.mem
def status := decide (r.ready .narrow ∧ largest r (r.count .narrow) < limit)
def spec := model .narrow status final

theorem success_iff : (spec r).ok = true ↔
    r.ready .narrow ∧ ∀ i < r.count .narrow, finite (r.number .narrow i) := by
  simp only [spec,model,status,decide_eq_true_eq,below]

theorem mismatch (h : ¬r.ready .narrow) : (spec r).ok = false ∧ (spec r).final = r.mem := by
  simp [spec,model,status,final,h]

theorem output_map (ok : r.ready .narrow) :
    Interleaving.Confined (Interleaving.covers r.dst) r.mem (spec r).final ∧
      ∀ i < r.count .narrow, r.dst.wordAt (spec r).final (i*2) .u16le =
        (raw (r.src.wordAt r.mem (i*4) .u32le)).toUInt64 := by
  simp only [spec,model,final,if_pos ok]
  exact ⟨r.writes_confined ok (Nat.le_refl _),fun _ h => r.written (raw_fits _) ok (Nat.le_refl _) h⟩

/-- On success the complete output agrees with ordinary numerical narrowing. -/
theorem accepted (ok : (spec r).ok = true) : (spec r).final = r.final .narrow := by
  obtain ⟨ready,all⟩ := (success_iff r).mp ok
  have same (k) (inside : k ≤ r.count .narrow) : image r k = r.image .narrow k := by
    induction k with
    | zero => rfl
    | succ i ih =>
      change RepeatedStores.writeField _ (image r i) _ (value r i) _ = _
      rw [ih (by omega),value,raw_eq_narrow (all i inside)]
      rfl
  simp only [spec,model,final,Windows.final,if_pos ready]
  exact same _ (Nat.le_refl _)

end ViveProofs.Libraries.Authored.Numbers.Rows.Finite
