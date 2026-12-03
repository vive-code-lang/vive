-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.JoinProof
import Vive.Core.Typing.Positions.Reachable

/-! The compiler’s raw join preserves the declared source on any
    owned position carrying a loan. The first incoming row suffices. -/
namespace Vive.Core.Check.Flow.Product
open Typing (Env Roots)
open Result

open Typing (Attributed)
variable {g : Env} {a b : Live} {slots : Array Slot}

private theorem unprojected (h : g.roots i = some (.exact p field)) : field = none := by
  unfold Env.roots Typing.origins at h
  obtain ⟨o,_,eq⟩ := Option.map_eq_some.mp h
  cases o <;> simp [LoanOrigin.mapM,pure,bind,Id.run] at eq
  exact eq.2.symm

theorem attributed_join (valid : Attributed g a) (width : a.size = slots.size)
    (types : ∀ i, slots[i]!.ty = g.ty i) (join_ : joinLive slots a b = .ok z) : Attributed g (z.getD a) := by
  obtain ⟨len,_,cell⟩ := joinLive_selected width join_
  intro i expected found kind name got
  have bound := (Array.getElem?_eq_some_iff.mp got).1
  have ai : i < a.size := len ▸ bound
  have le := (Join.chosen (cell i (width ▸ ai))).1
  have now : (z.getD a)[i]! = .loan found := by simp [getElem!_def,got]
  rw [now,getElem!_pos a i ai] at le
  rcases le with same | ⟨_,bad⟩ | ⟨p,field,old,e⟩ | ⟨_,loan,_⟩
  · exact valid i expected found kind name (by simp [ai,same])
  · contradiction
  · have old_ := valid i expected (.exact p field) kind name (by simp [ai,old])
    have plain := unprojected (old_.symm ▸ name)
    cases plain
    exact (SlotState.loan.inj e).trans old_
  rw [types,kind] at loan
  contradiction

end Vive.Core.Check.Flow.Product
