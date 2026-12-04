-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Shape
import ViveProofs.Renderer.Views.Region.Window

/-!
A compressed shape check admits exactly the input ranges that cover the consecutive elements of every checked stream.
-/

namespace ViveProofs.Renderer.Views.Region

open Vive.C.Views.Region

def Linear (s : Shape) := ∀ t ∈ s.streams, t.test = Window.linear t.test.width ∧ 0 < t.test.width.toNat

theorem ready_iff (linear : Linear s) :
    s.ready words sizes = true ↔
      (∀ c ∈ s.tests, c.1.eval words ≤ c.2) ∧
      ((words s.stop).toNat ≤ (s.start.eval words).toNat ∨
        ∀ b ∈ s.streams, (words s.stop).toNat * b.test.width.toNat ≤ (sizes b.length).toNat) := by
  simp only [Shape.ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    by_cases skip : (words s.stop).toNat ≤ (s.start.eval words).toNat
    · exact .inl skip
    right
    intro b hb
    obtain ⟨chk,pos⟩ := linear b hb
    have per := h b hb
    rw [chk] at per
    exact ((check_iff pos).mp per).resolve_left skip
  · intro h b hb
    obtain ⟨chk,pos⟩ := linear b hb
    rw [chk]
    exact (check_iff pos).mpr (h.imp_right (fun fits => fits b hb))

theorem traversal (linear : Linear s) (ok : s.ready words sizes) (use_ : b ∈ s.streams)
    (afterStart : s.start.eval words ≤ i) (beforeLimit : i < words s.stop) :
    (i * b.test.width).toNat = i.toNat * b.test.width.toNat ∧
      i.toNat * b.test.width.toNat + b.test.width.toNat ≤ (sizes b.length).toNat ∧
      (i + 1).toNat = i.toNat + 1 := by
  obtain ⟨shape,pos⟩ := linear b use_
  simp only [Shape.ready,Bool.and_eq_true,List.all_eq_true] at ok
  have hit := ok.2 b use_
  rw [shape] at hit
  exact iteration pos hit (UInt64.le_iff_toNat_le.mp afterStart) (UInt64.lt_iff_toNat_lt.mp beforeLimit)

end ViveProofs.Renderer.Views.Region
