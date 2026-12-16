-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Path

/-! Reached accesses can match a subfield of the guarded window.
    For a bounds check alone they may also start earlier in the
    same view, with width at most that of the guarded cell. -/
namespace ViveProofs.Renderer.Views.Ordinal
open Vive.Core Reference Native.ViewC.Ordinal

open Optimizer.Elision (values Form)
variable {x y k : UInt64}

theorem Fits.address (w : Window) (pass : Fits w start k) (visited : i < k.toNat) :
    0 ≤ number w.position start i ∧ number w.position start i + w.span.width ≤ w.extent.eval (values start) ∧
    w.extent.eval (values start) < (2^64 : Int) := by
  obtain ⟨base,size,initial,extent,fitted⟩ := pass
  have inside := w.span.covers fitted visited
  have top := size.toNat_lt
  rw [extent]
  simp only [number,Window.position,Form.eval_plus,Form.eval_literal,initial,Int.mul_comm (i:Int)]
  simp only [Loops.Span.index] at inside
  omega

def Within (w : Window) (start : Slots) (lap offset width : Nat) :=
  ∃ displacement : Nat, displacement+width ≤ w.span.width ∧ (offset:Int) = number w.position start lap + displacement

/-- Exact containment is still available for consumers that require it. -/
abbrev Located (earlier : Bool) (w : Window) (start : Slots) (lap offset width : Nat) :=
  if earlier then Within w start lap offset width ∨
    ((offset : Int) ≤ number w.position start lap ∧ width ≤ w.span.width)
  else Within w start lap offset width

theorem offset_bound {w : Window} (h : w.boundsOffset z) (lo : 0 ≤ number w.position start i) :
    0 ≤ number z start i ∧ number z start i ≤ number w.position start i := by
  simp only [Window.boundsOffset,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with eq | ⟨⟨positive,smaller⟩,eq⟩
  · rw [←eq]; exact ⟨lo, Int.le_refl _⟩
  have ratio := congrArg (fun lane => number lane start i) eq
  simp only [Lane.scale,plus,constant,Int.zero_add] at ratio
  have lower := Int.mul_nonneg (Int.le_of_lt positive) lo
  have upper := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt smaller) lo
  rw [ratio] at lower upper
  have stride := Int.lt_trans positive smaller
  exact ⟨Int.nonneg_of_mul_nonneg_right lower stride,Int.le_of_mul_le_mul_left upper stride⟩

theorem Holds.visit (h : Holds row start j i s) (final : FinalTest l x y k j)
    (active : row.active || l.trip.postTest) : i < k.toNat := by
  have le := h.through
  have size := final.ordinal
  by_cases post : l.trip.postTest
  · rw [if_pos post] at size; omega
  · have := h.active (by simpa [post] using active)
    rw [if_neg post] at size; omega

private theorem wrappedTerms (xs : Optimizer.Elision.Terms) :
    Same (Optimizer.Elision.Terms.eval s (xs.map fun (v,k) => (v,k % 2^64))) (xs.eval s) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨v,k⟩ := a
    simp only [Same,List.map_cons,Optimizer.Elision.Terms.eval] at *
    rw [Int.add_emod,ih,Int.mul_emod,Int.emod_emod,←Int.mul_emod,←Int.add_emod]

theorem wrapped (x : Lane) : Same (number x.wrapped start i) (number x start i) := by
  simp only [Same,number,Lane.wrapped,Form.eval]
  have terms := wrappedTerms (s:=values start) x.first.terms
  simp only [Same] at terms
  have dist : (i:Int) * (x.step % 2^64) % (2^64) = (i:Int) * x.step % (2^64) := by
    rw [Int.mul_emod,Int.emod_emod,←Int.mul_emod]
  omega

theorem Holds.access (h : Holds row start j i s) (opened : Opened l start x y k) (final : FinalTest l x y k j)
    (active : row.active || l.trip.postTest) (member : w ∈ l.windows) (used : matches_ row.fields a w earlier)
    (pos : readArg s a.index = .ok idx) :
    i < k.toNat ∧ Located earlier w start i idx.toNat a.width ∧ idx.toNat + a.width ≤ Optimizer.Elision.extent s a.owner := by
  have visit := h.visit final active
  obtain ⟨lo,hi,top⟩ := (opened.windows w member).address w visit
  simp only [matches_,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at used
  cases hit : Native.ViewC.Ordinal.read row.fields a.index with
  | none => simp [hit] at used
  | some z =>
    have index := h.describes.read hit pos
    have extent := h.describes.at_ used.1
    change Same (Optimizer.Elision.extent s a.owner) (number ⟨w.extent,0⟩ start i) at extent
    simp only [Same,number,Int.mul_zero,Int.add_zero] at extent
    simp only [hit,Option.any_some,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at used
    rcases used.2 with inside | ⟨⟨allowed,width⟩,scaled⟩
    · let d := w.displacement z
      have room : d+a.width ≤ w.span.width ∧ z.wrapped = (w.position.add (.constant d)).wrapped := by
        simpa [Window.includes,d] using inside
      have anchor := wrapped (start:=start) (i:=i) z
      rw [room.2] at anchor
      have value : Same idx.toNat (number (w.position.add (.constant d)) start i) :=
        (index.trans anchor.symm).trans (wrapped _)
      rw [plus,constant] at value
      have same := value.exact_ (by omega) (by omega)
      have member_ : Within w start i idx.toNat a.width := ⟨d,room.1,by omega⟩
      exact ⟨visit,by cases earlier <;> simp [Located,member_],by omega⟩
    · obtain ⟨sign,upper⟩ := offset_bound scaled lo
      have same := index.exact_ sign (by omega)
      rw [allowed]
      exact ⟨visit,.inr ⟨by omega,width⟩,by omega⟩

theorem visited (cert : Audit q head members l) (opened : Opened l start x y k) (shape : q.decl.slots.length ≤ start.size)
    (path : Path q head members policy start i pc s) (site : cert.covers pc a earlier) (pos : readArg s a.index = .ok idx) :
    ∃ w ∈ l.windows, i < k.toNat ∧ Located earlier w start i idx.toNat a.width ∧
      idx.toNat + a.width ≤ Optimizer.Elision.extent s a.owner := by
  obtain ⟨j,final⟩ := opened.finalTest
  have live := ordinal cert opened final shape path
  obtain ⟨active,exists_⟩ := Bool.and_eq_true_iff.mp site
  obtain ⟨w,member,hit⟩ := List.any_eq_true.mp exists_
  exact ⟨w,member,live.access opened final active member hit pos⟩

end ViveProofs.Renderer.Views.Ordinal
