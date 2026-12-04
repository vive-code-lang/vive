-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Counted.Run

/-! Enumerate the physical column positions when the body reaches
    its backedge. A truncated prefix covers the first visits up to
    an early exit or a finite observation budget. -/
namespace ViveProofs.Renderer.Views.Tile
open Vive.C.Views.Counted

theorem plusOne {x n : UInt64} (h : x.toNat < n.toNat) : (x+1).toNat = x.toNat+1 := by
  have bound := UInt64.toNat_lt n
  rw [UInt64.toNat_add]
  change (x.toNat + 1) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

def columns : Nat → Cursor → List Nat
  | 0,_ => []
  | k+1,c => if c.active then c.lap.toNat :: columns k c.advance else []

theorem visits (c : Cursor) (k : Nat) :
    columns k c = List.range' c.lap.toNat (min k (c.laps.toNat - c.lap.toNat)) := by
  induction k generalizing c with
  | zero => simp [columns]
  | succ k ih =>
    rw [columns,Cursor.active]
    by_cases active : c.lap.toNat < c.laps.toNat
    · have go := UInt64.lt_iff_toNat_lt.mpr active
      have pos' : c.advance.lap.toNat = c.lap.toNat+1 := plusOne active
      have same : c.advance.laps = c.laps := rfl
      have n : min (k+1) (c.laps.toNat - c.lap.toNat) = min k (c.laps.toNat - (c.lap.toNat+1)) + 1 := by omega
      simp only [go,decide_true,↓reduceIte,ih,pos',same,n,List.range'_succ]
    · have empty : c.laps.toNat - c.lap.toNat = 0 := by omega
      simp [UInt64.lt_iff_toNat_lt,active,empty]

theorem complete (n : UInt64) (loop : Loop) :
    columns n.toNat ⟨loop,0,n,0,true⟩ = List.range' 0 n.toNat := by
  simp [visits]

end ViveProofs.Renderer.Views.Tile
