-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Tiling.Span

/-! The C subtraction and addition in the tile endpoint are
    exact. The nested loops have the same active columns, next
    column and terminal column as a single increasing loop. -/
namespace ViveProofs.Renderer.Views.Tile
open Vive.C.Views.Tiling
variable {width start n pos : UInt64} {s : Span}

def SpanValid (s : Span) (p n : UInt64) :=
  0 < s.width.toNat ∧ s.start.toNat ≤ p.toNat ∧ s.stop.toNat ≤ n.toNat ∧ (p.toNat < n.toNat → p.toNat < s.stop.toNat)

def Grid : Option Span → UInt64 → UInt64 → UInt64 → Prop
  | none,_,_,_ => True
  | some span,lap,laps,p => lap = p ∧ SpanValid span lap laps

theorem endpoint (h : start.toNat ≤ n.toNat) :
    (enter width n start).stop.toNat = min n.toNat (start.toNat+width.toNat) := by
  have sub := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
  have bound := UInt64.toNat_lt n
  unfold enter
  split
  · rename_i lt
    rw [UInt64.lt_iff_toNat_lt,sub] at lt
    dsimp
    omega
  · rename_i ge
    rw [UInt64.lt_iff_toNat_lt,sub] at ge
    change (start+width).toNat = _
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega

theorem entering (positive : 0 < width.toNat) (h : start.toNat ≤ n.toNat) : SpanValid (enter width n start) start n := by
  refine ⟨positive,Nat.le_refl _,?_,?_⟩ <;> rw [endpoint h] <;> omega

theorem plusOne {x n : UInt64} (h : x.toNat < n.toNat) : (x+1).toNat = x.toNat+1 := by
  have bound := UInt64.toNat_lt n
  rw [UInt64.toNat_add]
  change (x.toNat + 1) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem SpanValid.next (h : SpanValid s pos n) (lt : pos.toNat < n.toNat) :
    (s.next pos n).1 = pos+1 ∧ SpanValid (s.next pos n).2 (pos+1) n := by
  have npos := plusOne lt
  obtain ⟨positive,start_,stop_,live⟩ := h
  have := live lt
  rw [Span.next]
  split
  · rename_i stay
    rw [UInt64.lt_iff_toNat_lt] at stay
    exact ⟨rfl,positive,show s.start.toNat ≤ (pos+1).toNat by omega,stop_,fun _ => stay⟩
  · rename_i move
    rw [UInt64.lt_iff_toNat_lt] at move
    have eq : s.stop = pos+1 := UInt64.toNat_inj.mp (by omega)
    exact ⟨eq,by rw [←eq]; exact entering positive stop_⟩

variable {band : Option Span} {i : UInt64}

theorem Grid.test (valid : Grid band pos n i) : active band pos n = decide (pos < n) := by
  cases band with
  | none => rfl
  | some b =>
    obtain ⟨_,_,lo,hi,inside⟩ := valid
    by_cases live : pos.toNat < n.toNat
    · have entry : b.start.toNat < n.toNat := by omega
      simp [active,UInt64.lt_iff_toNat_lt,live,entry,inside live]
    · have stop_ : ¬ pos.toNat < b.stop.toNat := by omega
      simp [active,UInt64.lt_iff_toNat_lt,live,stop_]

theorem Grid.advance (h : Grid band pos n i) (lt : pos.toNat < n.toNat) :
    (advance band pos n).1 = pos+1 ∧ Grid (advance band pos n).2 (pos+1) n (i+1) := by
  cases band with
  | none => exact ⟨rfl,True.intro⟩
  | some b =>
    obtain ⟨rfl,valid⟩ := h
    obtain ⟨eq,next⟩ := valid.next lt
    exact ⟨eq,rfl,next⟩

end ViveProofs.Renderer.Views.Tile
