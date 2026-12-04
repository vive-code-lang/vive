-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Region.Matrix.Index
import ViveProofs.Renderer.Views.Region.Loop

/-!
# Exact admission for a rectangular reduction

A traversal from row zero has a strictly increasing induction
variable, so the dynamic direction test accepts every reached
row. The two prefix extents advance by one entire row of input
samples and one output sample. Empty rows still publish their
seed, while an empty matrix touches neither view.
-/

namespace ViveProofs.Renderer.Views.Region.Matrix

open Vive.C.Views.Region.Matrix (Shape Size Progress)

def Covers (b : Size) (w n : Nat) :=
  n*b.cols.toNat*w ≤ b.source.toNat ∧ n*w ≤ b.result.toNat

theorem prefix_covers (ok : Covers b w n) (h : k ≤ n) : Covers b w k :=
  ⟨Nat.le_trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_right b.cols.toNat h)) ok.1,
    Nat.le_trans (Nat.mul_le_mul_right w h) ok.2⟩

private def before (i : UInt64) : Progress → Prop
  | .first => True
  | .tracked j dir => j < i ∧ (dir = 0 ∨ dir = 1)

private theorem advancing (h : before i trail) (enter : i < stop) :
    ∃ next, trail.observe i = some next ∧ before (i+1) next := by
  have lt : i < i+1 := by rw [UInt64.lt_iff_toNat_lt,increment enter]; omega
  cases trail with
  | first => exact ⟨.tracked i 0,rfl,lt,.inl rfl⟩
  | tracked j d =>
    obtain ⟨prev,same⟩ := h
    have rev : ¬ i < j := by rw [UInt64.lt_iff_toNat_lt] at prev ⊢; omega
    refine ⟨.tracked i 1,?_,lt,.inr rfl⟩
    rcases same with rfl|rfl <;> simp [Progress.observe,prev,rev]

variable {w : UInt64} (pos : 0 < w.toNat) (b : Size)
include pos

private theorem walk (i : UInt64) (trail : Progress) (n : Nat) (remaining : i.toNat+n = b.rows.toNat)
    (prior : before i trail) (covers : Covers b w.toNat i.toNat) :
    (Shape.linear w).walk b i trail n ↔ Covers b w.toNat b.rows.toNat := by
  induction n generalizing i trail with
  | zero =>
    simp only [Nat.add_zero] at remaining
    rw [remaining] at covers
    simp [Shape.walk,UInt64.lt_iff_toNat_lt,remaining,covers]
  | succ n ih =>
    have enter : i < b.rows := UInt64.lt_iff_toNat_lt.mpr (by omega)
    obtain ⟨next,going,progress⟩ := advancing prior enter
    have successor := increment enter
    have count : (i+1).toNat + n = b.rows.toNat := by omega
    rw [Shape.walk,if_pos enter,going]
    simp only [Bool.and_eq_true,input_bound pos b i covers.1,output_bound pos,←successor]
    change Covers b w.toNat (i+1).toNat ∧ _ ↔ _
    constructor
    · rintro ⟨first,rest⟩
      exact (ih (i+1) next count progress first).mp rest
    · intro final
      have prefix_ := prefix_covers final (show (i+1).toNat ≤ b.rows.toNat by omega)
      exact ⟨prefix_,(ih (i+1) next count progress prefix_).mpr final⟩

theorem admitted : (Shape.linear w).ready b ↔ Covers b w.toNat b.rows.toNat :=
  walk pos b 0 .first _ (by simp) True.intro (by simp [Covers])

theorem store_span (ok : Covers b w.toNat b.rows.toNat) (inside : i < b.rows) :
    (i*w).toNat = i.toNat*w.toNat ∧ i.toNat*w.toNat + w.toNat ≤ b.result.toNat := by
  have h := (prefix_covers ok (UInt64.lt_iff_toNat_lt.mp inside)).2
  rw [Nat.succ_mul] at h
  have n := UInt64.toNat_lt b.result
  exact ⟨by rw [UInt64.toNat_mul,Nat.mod_eq_of_lt (by omega)],h⟩

theorem load_span (ok : Covers b w.toNat b.rows.toNat) (row : i < b.rows) (col : j < b.cols) :
    let z := i.toNat*b.cols.toNat+j.toNat
    (i*b.cols+j).toNat = z ∧ ((i*b.cols+j)*w).toNat = z*w.toNat ∧ z*w.toNat + w.toNat ≤ b.source.toNat := by
  have n := UInt64.toNat_lt b.source
  have rows := (prefix_covers ok (UInt64.lt_iff_toNat_lt.mp row)).1
  have cols := UInt64.lt_iff_toNat_lt.mp col
  let z := i.toNat*b.cols.toNat+j.toNat
  have hi : z+1 ≤ (i.toNat+1)*b.cols.toNat := by rw [Nat.succ_mul];omega
  have fit := Nat.le_trans (Nat.mul_le_mul_right w.toNat hi) rows
  rw [Nat.succ_mul] at fit
  have large : z ≤ z*w.toNat := by simpa using Nat.mul_le_mul_left z pos
  have ix : (i*b.cols+j).toNat = z := by
    rw [UInt64.toNat_add,UInt64.toNat_mul,Nat.mod_eq_of_lt (show i.toNat*b.cols.toNat<2^64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨ix,by rw [UInt64.toNat_mul,ix,Nat.mod_eq_of_lt (by omega)],fit⟩

end ViveProofs.Renderer.Views.Region.Matrix
