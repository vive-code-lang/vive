-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Transfer.Actions
import Vive.C.Resources.Transfer.Results
import Vive.Core.IndexedBuffer.Operations

/-! The word-aligned byte snapshot computed by the native helper
implements the corresponding Core array transformation, including
self copies, empty intervals and overlapping ranges. -/
namespace Vive.C.Resources.Transfer

open Vive.Core

variable {xs : Array α} {i : Input}

def position (m : Mode) (i : Input) := if m = .copy then i.dest.toNat else i.storage.len

theorem applies (len : xs.size = i.storage.len) (used : accepts m i) :
    (action m i 8).apply xs = splice xs i.first.toNat (position m i) i.count := by
  have lower := used.1
  have upper := used.2.1
  have src : i.first.toNat+i.count ≤ xs.size := by unfold Input.count; omega
  cases m <;> simp only [action,position] <;> split
  · rename_i equality
    have cap : i.dest.toNat+i.count ≤ i.storage.len := used.2.2
    have no : i.first.toNat = i.dest.toNat ∨ i.count = 0 := by
      rcases equality with e | e
      · right; simp [Input.count,e]
      · left; rw [e]
    exact (same src (by omega) no).symm
  · simp [Effect.apply]
  · rename_i empty
    exact (same src (d := i.storage.len) (by omega) (.inr empty)).symm
  · simp [Effect.apply]

def within (m : Mode) (i : Input) (xs : Array α) :=
  match m with
  | .copy => IndexedBuffer.copyWithin xs i.first.toNat i.stop.toNat i.dest.toNat
  | .extend => IndexedBuffer.extendWithin xs i.storage.capacity i.first.toNat i.stop.toNat

theorem maps (f : α → β) (m : Mode) (i : Input) (xs : Array α) :
    within m i (xs.map f) = (within m i xs).map (·.map f) := by
  cases m <;> simp only [within,IndexedBuffer.copyWithin,IndexedBuffer.extendWithin,Array.size_map] <;>
    split <;> simp [Array.map_extract,Array.map_append]

theorem values (len : xs.size = i.storage.len) (m : Mode) :
    (plan m i 8).map (·.apply xs) = within m i xs := by
  have copy_ : (i.first.toNat ≤ i.stop.toNat ∧ i.stop.toNat ≤ xs.size ∧ i.dest.toNat ≤ xs.size ∧
      i.stop.toNat-i.first.toNat ≤ xs.size-i.dest.toNat) ↔ accepts .copy i := by
    simp only [accepts,Input.count]
    omega
  have extend_ : (i.first.toNat ≤ i.stop.toNat ∧ i.stop.toNat ≤ xs.size ∧
      xs.size+(i.stop.toNat-i.first.toNat) ≤ i.storage.capacity) ↔ accepts .extend i := by
    simp only [accepts,Input.count,len]
  by_cases use_ : accepts m i
  case neg =>
    cases m <;> simp only [within,plan,IndexedBuffer.copyWithin,IndexedBuffer.extendWithin,copy_,extend_,if_neg use_,Option.map]
  rw [plan,if_pos use_]
  change some ((action m i 8).apply xs) = _
  rw [applies len use_]
  have stop : i.first.toNat+i.count = i.stop.toNat := by have := use_.1; unfold Input.count; omega
  cases m
  · simp only [within,IndexedBuffer.copyWithin,copy_,if_pos use_,position,↓reduceIte,splice,stop]
    rfl
  · have right : xs.extract (xs.size+i.count) xs.size = #[] := Array.size_eq_zero_iff.mp (by simp; omega)
    simp only [within,IndexedBuffer.extendWithin,extend_,if_pos use_,splice,stop]
    rw [show position .extend i = xs.size from len.symm]
    simp [right]

theorem limited (ok : Valid i) (outcome : plan m i w = some effect) : effect.len ≤ i.storage.capacity := by
  unfold plan at outcome
  split at outcome <;> try contradiction
  rename_i use_
  cases Option.some.inj outcome
  cases m <;> simp only [action] <;> split <;> first | exact ok.1 | exact use_.2.2

theorem linked_read (checked_ : checked header) (ok : Valid i) (size_ : i.storage.capacity*8 < 2^64)
    (len : xs.size = i.storage.len) (run_ : run header m i 8 = some (some e)) (lane : j < 8) :
    within m i xs = some (e.apply xs) ∧ (e.apply xs).size = e.len ∧ e.len ≤ i.storage.capacity ∧
      (e.apply xs)[k]? = xs[e.originByte (k*8+j)/8]? ∧ e.originByte (k*8+j)%8 = j := by
  rw [linked (w := 8) checked_ ok size_] at run_
  have hit : plan m i 8 = some e := Option.some.inj run_
  exact ⟨by rw [← values len,hit]; rfl,size_eq len hit,limited ok hit,reads len hit lane⟩

end Vive.C.Resources.Transfer
