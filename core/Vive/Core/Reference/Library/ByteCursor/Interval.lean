-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCursor.Model

/-! Translate the wire-format endpoints to mathematical coordinates.
    A successful read returns exactly the requested end of the range. -/
namespace Vive.Core.Reference.Library.ByteCursor

namespace Interval
theorem length (s : Interval) (ord : s.ordered) : s.count.toNat=s.stop.toNat - s.first.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ord)
theorem fits (s : Interval) (ord : s.ordered) : s.room n ↔ s.first.toNat+n.toNat ≤ s.stop.toNat := by
  rw [room,UInt64.le_iff_toNat_le,length s ord]
  unfold ordered at ord
  omega
theorem start (s : Interval) (ord : s.ordered) (yes : s.room n) (back : Bool) :
    (s.pos back n).toNat=if back then s.stop.toNat-n.toNat else s.first.toNat := by
  have bound := (s.fits ord).mp yes
  cases back
  · rfl
  · exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
theorem extent (s : Interval) (ord : s.ordered) (yes : s.room n) (back : Bool) :
    s.first.toNat ≤ (s.pos back n).toNat ∧ (s.pos back n).toNat+n.toNat ≤ s.stop.toNat := by
  rw [start s ord yes]
  have bound := (s.fits ord).mp yes
  split <;> omega

structure Motion (s t : Interval) (left right : Nat) : Prop where
  first : s.first.toNat+left=t.first.toNat
  stop : t.stop.toNat+right=s.stop.toNat
  ordered : t.ordered
theorem Motion.same (ord : s.ordered) : Motion s s 0 0 := ⟨rfl,rfl,ord⟩
theorem Motion.encloses (m : Motion s t x y) : s.encloses t := by
  have := m.first; have := m.stop
  unfold Interval.encloses; simp only [UInt64.le_iff_toNat_le]; omega
theorem Motion.distance (m : Motion s t x y) : t.count.toNat+x+y=s.count.toNat := by
  have a := m.first; have b := m.stop; have c := m.ordered
  unfold Interval.ordered at c
  rw [length t m.ordered,length s (by unfold Interval.ordered; omega)]
  omega
theorem Motion.trans (m : Motion s t x y) (n : Motion t u z w) : Motion s u (x+z) (y+w) :=
  ⟨by rw [←Nat.add_assoc,m.first,n.first],by rw [Nat.add_comm y,←Nat.add_assoc,n.stop,m.stop],n.ordered⟩
theorem travel (s : Interval) (ord : s.ordered) (yes : s.room n) (back : Bool) :
    Motion s (s.advance back n) (if back then 0 else n.toNat) (if back then n.toNat else 0) := by
  have bound := (s.fits ord).mp yes
  have low : (s.first+n).toNat=s.first.toNat+n.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bound s.stop.toNat_lt)]
  have high : (s.stop-n).toNat=s.stop.toNat-n.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  cases back
  · exact ⟨low.symm,rfl,by change (s.first+n).toNat≤s.stop.toNat; omega⟩
  · exact ⟨rfl,by change (s.stop-n).toNat+n.toNat=s.stop.toNat; omega,
      by change s.first.toNat≤(s.stop-n).toNat; omega⟩
end Interval

namespace Request
def offset (r : Request) (back : Bool) :=
  if back then r.range.stop.toNat-r.width.toNat else r.range.first.toNat
def window (r : Request) (back : Bool) :=
  let base := if r.width.toNat = 0 then r.view.start else r.view.start+r.offset back
  {r.view with start:=base,length:=r.width.toNat}
theorem selected (r : Request) (valid : r.toState.valid) (back : Bool) :
    r.piece back = if r.range.room r.width then some (r.window back) else none := by
  by_cases room : r.range.room r.width
  · have ord := valid.2.1
    have fit : (r.pos back).toNat+r.width.toNat≤r.view.length :=
      Nat.le_trans (r.range.extent ord room back).2 valid.2.2
    rw [piece,if_pos room,if_pos room,ByteView.window,if_neg (Nat.not_lt.mpr fit)]
    have at_ : (r.pos back).toNat=r.offset back := r.range.start ord room back
    simp [at_,window]
  · simp [piece,room]
theorem valid_iff (r : Request) (valid : r.toState.valid) (back : Bool) :
    (r.piece back).isSome ↔ r.range.first.toNat+r.width.toNat ≤ r.range.stop.toNat := by
  rw [selected r valid,←r.range.fits valid.2.1]
  split <;> simp_all
theorem read_bytes (r : Request) (valid : r.toState.valid) (back : Bool) (out : r.piece back=some v) (ok : i<v.length) :
    Bytes.byte r.mem v i=Bytes.byte r.mem r.view (r.offset back+i) := by
  rw [selected r valid] at out
  split at out
  · cases Option.some.inj out
    change i<r.width.toNat at ok
    simp [window,Bytes.byte,show r.width.toNat ≠ 0 by omega,Nat.add_assoc]
  · contradiction
end Request

end Vive.Core.Reference.Library.ByteCursor
