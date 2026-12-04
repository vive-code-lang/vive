-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Erase
import ViveProofs.Inference.Bodies.Conversions.Selection

/-! A potential default is attached to every converted
    operand. The compiler can omit it when the operand
    is already fixed. We compare the recorded and
    potential hints at the remaining open positions. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

open Elaboration.Defaults (Unassigned WithHints)

def recorded (q : Problem) : Suggestions := q.defaults.toList.map fun d => (d.2.2.1,d.2.2.2)

def Unfixed (q : Problem) (v : Var) := Unassigned (Model q.store) v

theorem Moves.open_ (h : Moves q z cs phase) (free : Unfixed z i) : Unfixed q i := by
  rintro ⟨t,f⟩
  exact free ⟨t,fun σ m => f σ (h.models m)⟩

structure Records (q z : Problem) (hs : Suggestions) : Prop where
  valid : recorded z ⊆ recorded q ++ hs
  all : ∀ p ∈ recorded q ++ hs, Unfixed z p.1 → p ∈ recorded z

theorem Records.same (eq : z.defaults = q.defaults) : Records q z [] := by
  have h : recorded z = recorded q := by simp [recorded,eq]
  exact ⟨by simp [h],by rw [h,List.append_nil]; exact fun _ x _ => x⟩

theorem Records.then (a : Records q z xs) (b : Records z u ys) (g : Moves z u cs phase) :
    Records q u (xs ++ ys) := by
  constructor
  · intro p h
    rw [←List.append_assoc]
    exact List.mem_append.mpr ((List.mem_append.mp (b.valid h)).imp_left fun k => a.valid k)
  · intro p h open_
    rw [←List.append_assoc] at h
    exact b.all p (List.mem_append.mpr ((List.mem_append.mp h).imp_left fun k => a.all p k (g.open_ open_))) open_

theorem Records.allocated (h : Records q z hs) (empty_ : q.defaults = #[]) (bound : Scoped z.store.size hs) :
    ∀ i ∈ z.defaults.toList, i.2.2.1 < z.store.size := by
  intro i mem
  have v := h.valid (show (i.2.2.1,i.2.2.2) ∈ recorded z from List.mem_map.mpr ⟨i,mem,rfl⟩)
  exact bound _ (show (i.2.2.1,i.2.2.2) ∈ hs by simpa [recorded,empty_] using v)

theorem Records.interprets (h : Records q z hs) (empty_ : q.defaults = #[]) :
    WithHints (Model z.store) z.defaults σ ↔ Model z.store σ ∧ Adopts (Model z.store) hs σ := by
  have empty : recorded q ++ hs = hs := by simp [recorded,empty_]
  apply and_congr_right
  intro _
  constructor
  · intro h_ d mem free
    obtain ⟨x,hit,eq⟩ := List.mem_map.mp (h.all d (empty.symm ▸ mem) free)
    cases eq
    exact h_ x hit free
  · intro h_ x mem free
    have v : (x.2.2.1,x.2.2.2) ∈ recorded z := List.mem_map.mpr ⟨x,mem,rfl⟩
    exact h_ _ (empty ▸ h.valid v) free

end ViveProofs.Inference.Bodies.Conversions
