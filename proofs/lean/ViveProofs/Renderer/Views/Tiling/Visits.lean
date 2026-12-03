-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Run
import ViveProofs.Renderer.Views.Tiling.Span

/-! Enumerate the physical column positions when the body reaches
    its backedge. A truncated prefix covers the first visits up to
    an early exit or a finite observation budget. -/
namespace ViveProofs.Renderer.Views.Tile
open Vive.C.Views.Counted
open Vive.C.Views.Tiling

def columns : Nat → Cursor → List Nat
  | 0,_ => []
  | k+1,c => if c.active then c.lap.toNat :: columns k c.advance else []

theorem visits (c : Cursor) (grid : Grid c.band c.lap c.laps pos) (k : Nat) :
    columns k c = List.range' c.lap.toNat (min k (c.laps.toNat - c.lap.toNat)) := by
  induction k generalizing c pos with
  | zero => simp [columns]
  | succ k ih =>
    rw [columns,Cursor.active,grid.test]
    by_cases active : c.lap.toNat < c.laps.toNat
    · have go := UInt64.lt_iff_toNat_lt.mpr active
      obtain ⟨bump,matched⟩ := grid.advance active
      have lap : c.advance.lap = c.lap+1 := bump
      have keep : Grid c.advance.band c.advance.lap c.advance.laps (pos+1) := by
        simpa only [Cursor.advance,bump] using matched
      have pos' : c.advance.lap.toNat = c.lap.toNat+1 := by rw [lap,plusOne active]
      have same : c.advance.laps = c.laps := rfl
      have n : min (k+1) (c.laps.toNat - c.lap.toNat) = min k (c.laps.toNat - (c.lap.toNat+1)) + 1 := by omega
      simp only [go,decide_true,↓reduceIte,ih _ keep,pos',same,n,List.range'_succ]
    · have empty : c.laps.toNat - c.lap.toNat = 0 := by omega
      simp [UInt64.lt_iff_toNat_lt,active,empty]

theorem complete (width n : UInt64) (positive : 0 < width.toNat) (loop : Loop) :
    columns n.toNat ⟨loop,0,n,0,some (enter width n 0)⟩ = List.range' 0 n.toNat := by
  let c : Cursor := ⟨loop,0,n,0,some (enter width n 0)⟩
  have valid : Grid c.band c.lap c.laps 0 := ⟨rfl,entering positive (Nat.zero_le _)⟩
  simpa [c] using visits c valid n.toNat

end ViveProofs.Renderer.Views.Tile
