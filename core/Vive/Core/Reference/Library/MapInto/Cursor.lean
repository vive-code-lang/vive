-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Suffix

namespace Vive.Core.Reference.Library.MapInto

/-- The cleared prefix belongs to the cursor. No resident can precede its next index. -/
structure Cursor extends MapScan.Request where
  within : start.toNat ≤ t.width
  cleared : ∀ i, i < start.toNat → t.item i = none

namespace Cursor
def fresh (t : MapScan.Table) (policy : RunPolicy) (m : Memory) : Cursor :=
  ⟨⟨t,0,policy,m⟩,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem count (x : Cursor) : x.t.len = x.remaining := x.toRequest.whole x.within x.cleared

private def erase (t : MapScan.Table) (i : Nat) : MapScan.Table :=
  ⟨t.entries.setIfInBounds i none,t.mask,by simpa using t.fits⟩
@[simp] private theorem capacity (t : MapScan.Table) (i) : (erase t i).width=t.width := by
  simp [erase,MapScan.Table.width]
private theorem slots (t : MapScan.Table) (i) : (erase t i).cells=t.cells.set! i none := by
  simp [erase,MapScan.Table.cells,Array.set!_eq_setIfInBounds]

theorem found (x : Cursor) (h : x.hit.isSome) : x.start.toNat ≤ x.pos ∧ x.pos < x.t.width := by
  rcases x.first.1 with end_ | ⟨lo,hi,_⟩
  · rw [x.miss end_] at h
    contradiction
  · exact ⟨lo,hi⟩

def take (x : Cursor) (h : x.hit.isSome) : Cursor where
  toRequest := {x.toRequest.advance with t:=erase x.t x.pos}
  within := by
    rw [MapScan.Request.advance,UInt64.toNat_ofNat_of_lt' x.fit,capacity]
    have := x.found h
    simp [MapScan.Request.stop,h];omega
  cleared i prior := by
    change i<x.stop.toUInt64.toNat at prior
    rw [UInt64.toNat_ofNat_of_lt' x.fit] at prior
    simp only [MapScan.Request.stop,h,↓reduceIte] at prior
    change (erase x.t x.pos).item i=none
    by_cases same : x.pos=i
    · subst i
      have b : x.pos<x.t.entries.size := (x.found h).2
      simp [erase,MapScan.Table.item,Array.getElem?_setIfInBounds_self_of_lt b]
    · have before : x.t.item i = none := by
        by_cases h : i<x.start.toNat
        · exact x.cleared _ h
        · exact x.first.2 i (by omega) (by omega)
      simpa [erase,MapScan.Table.item,same] using before

theorem suffix (x : Cursor) (h : x.hit.isSome) : x.items = x.hit.toList ++ (x.take h).items := by
  have room : x.pos < x.stop.toUInt64.toNat := by
    rw [UInt64.toNat_ofNat_of_lt' x.fit];simp [MapScan.Request.stop,h]
  rw [x.toRequest.suffix]
  simp only [take,MapScan.Request.items,MapScan.Request.advance,MapScan.Table.items,erase,
    Array.toList_setIfInBounds,List.drop_set_of_lt room]

theorem row (x : Cursor) (h : x.hit.isSome) :
    (x.take h).t.row = .indexed (x.t.len-1) (x.t.cells.set! x.pos none) := by
  have rest : x.remaining=(x.take h).remaining+1 := by
    unfold MapScan.Request.remaining;rw [x.suffix h]
    cases e:x.hit with
    | none => have no := h; rw [e] at no; contradiction
    | some _ => simp
  rw [MapScan.Table.row,count,count x,rest,Nat.add_sub_cancel]
  rw [show (x.take h).t=erase x.t x.pos by rfl,slots]
end Cursor

end Vive.Core.Reference.Library.MapInto
