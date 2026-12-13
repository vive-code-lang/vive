-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Ordinal.Path

/-! The affine expression proved at a reached load or store equals
    the byte offset in the original guarded span, including signed
    steps, independent cursors, and scaled inputs. -/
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

theorem Holds.visit (h : Holds row start j i s) (final : FinalTest l x y k j)
    (active : row.active || l.trip.postTest) : i < k.toNat := by
  have le := h.through
  have size := final.ordinal
  by_cases post : l.trip.postTest
  · rw [if_pos post] at size; omega
  · have := h.active (by simpa [post] using active)
    rw [if_neg post] at size; omega

theorem Holds.access (h : Holds row start j i s) (opened : Opened l start x y k) (final : FinalTest l x y k j)
    (active : row.active || l.trip.postTest) (member : w ∈ l.windows) (used : matches_ row.fields a w)
    (pos : readArg s a.index = .ok idx) :
    i < k.toNat ∧ Within w start i idx.toNat a.width ∧ idx.toNat + a.width ≤ Optimizer.Elision.extent s a.owner := by
  have visit := h.visit final active
  obtain ⟨lo,hi,top⟩ := (opened.windows w member).address w visit
  simp only [matches_,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at used
  cases hit : Native.ViewC.Ordinal.read row.fields a.index with
  | none => simp [hit] at used
  | some z =>
    let d := w.displacement z
    have room : d+a.width ≤ w.span.width ∧ z = w.position.add (.constant d) := by
      simpa [hit,Window.includes,d] using used.2
    have index := h.describes.read hit pos
    rw [room.2,plus,constant] at index
    have width := room.1
    have same := index.exact_ (by omega) (by omega)
    have extent := h.describes.at_ used.1
    change Same (Optimizer.Elision.extent s a.owner) (number ⟨w.extent,0⟩ start i) at extent
    simp only [Same,number,Int.mul_zero,Int.add_zero] at extent
    refine ⟨visit,⟨d,width,?_⟩,?_⟩ <;> omega

theorem visited (cert : Audit q head members l) (opened : Opened l start x y k) (shape : q.decl.slots.length ≤ start.size)
    (path : Path q head members policy start i pc s) (site : cert.covers pc a) (pos : readArg s a.index = .ok idx) :
    ∃ w ∈ l.windows, i < k.toNat ∧ Within w start i idx.toNat a.width ∧
      idx.toNat + a.width ≤ Optimizer.Elision.extent s a.owner := by
  obtain ⟨j,final⟩ := opened.finalTest
  have live := ordinal cert opened final shape path
  obtain ⟨active,exists_⟩ := Bool.and_eq_true_iff.mp site
  obtain ⟨w,member,hit⟩ := List.any_eq_true.mp exists_
  exact ⟨w,member,live.access opened final active member hit pos⟩

end ViveProofs.Renderer.Views.Ordinal
