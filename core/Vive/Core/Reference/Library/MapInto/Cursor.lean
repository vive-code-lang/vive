-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Edit

namespace Vive.Core.Reference.Library.MapInto

/-- The cleared prefix belongs to the cursor. No resident can precede its next index. -/
structure Cursor extends MapScan.Request where
  within : start.toNat ≤ t.width
  cleared : ∀ i, i < start.toNat → t.item i = none

namespace Cursor
def fresh (t : MapScan.Table) (policy : RunPolicy) (m : Memory) : Cursor :=
  ⟨⟨t,0,policy,m⟩,Nat.zero_le _,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem count (x : Cursor) : x.t.len = x.remaining := x.toRequest.whole x.within x.cleared

def take (x : Cursor) (h : x.hit.isSome) : Cursor where
  toRequest := {x.toRequest.advance with t:=x.t.put x.pos none}
  within := by
    rw [x.next_start h,MapScan.Table.put_width];exact (x.found h).2
  cleared i prior := by
    change i<x.advance.start.toNat at prior
    rw [x.next_start h] at prior
    change (x.t.put x.pos none).item i=none
    by_cases same : x.pos=i
    · subst i
      have b : x.pos<x.t.entries.size := (x.found h).2
      simp [MapScan.Table.put,MapScan.Table.item,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt b]
    · have before : x.t.item i = none := by
        by_cases h : i<x.start.toNat
        · exact x.cleared _ h
        · exact x.first.2 i (by omega) (by omega)
      simpa [MapScan.Table.put,MapScan.Table.item,Array.set!_eq_setIfInBounds,same] using before

theorem suffix (x : Cursor) (h : x.hit.isSome) : x.items = x.hit.toList ++ (x.take h).items := by
  have room : x.pos<x.advance.start.toNat := by rw [x.next_start h];omega
  have eq : (x.take h).items=x.advance.items := MapScan.Table.later x.t none room
  rw [eq];exact x.toRequest.suffix

theorem row (x : Cursor) (h : x.hit.isSome) :
    (x.take h).t.row = .indexed (x.t.len-1) (x.t.cells.set! x.pos none) := by
  obtain ⟨k,eq⟩ := Option.isSome_iff_exists.mp h
  exact MapScan.Table.taken eq
end Cursor

end Vive.Core.Reference.Library.MapInto
