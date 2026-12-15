-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Locals.Stability
import Vive.Core.Native.ObjectC.Machine.Packing

namespace Vive.Core.Native.ObjectC.Locals
open C.Objects.Machine (Loan Datum slot rebase inherit)
open Machine (Scope Cells Match Store)
variable {c : Cells} {i : Nat}

theorem Frozen.bind (h : Frozen passed need ctx c outer ps) : Frozen passed need ctx (c ++ Array.replicate n none) outer ps := by
  intro i p hit
  by_cases fit : i < c.size
  · rw [Array.getElem?_append_left fit] at hit
    obtain ⟨ty,hold⟩ := h i p hit
    refine ⟨ty,fun read => ?_⟩
    obtain ⟨src,got⟩ := hold read
    refine ⟨src,?_⟩
    cases dep : p.depth with
    | zero =>
      rw [dep] at got
      change c[p.slot]?.join = _ at got
      have bound := (Array.getElem?_eq_some_iff.mp (Option.join_eq_some.mp got)).1
      change (c ++ Array.replicate n none)[p.slot]?.join = _
      rwa [Array.getElem?_append_left bound]
    | succ k => rw [dep] at got; exact got
  · rw [Array.getElem?_append_right (by omega),Array.getElem?_replicate] at hit
    split at hit <;> cases hit

theorem typed (shift : Nat → Nat) (h : Machine.Holds as base m k v d) : Machine.Holds as base m k v (rebase shift d) := by
  cases h with
  | number a b => exact .number a b
  | view h => exact .view h
  | packed x y => exact .packed x y
  | @incoming _ d _ _ e =>
    have h : rebase shift d = d := by cases e <;> rfl
    rw [h]
    exact .incoming e
  | empty z => exact .empty z
  | slice h live => exact .slice ⟨h.length,h.bound,h.fits,h.members⟩ live
  | external live o z len fields => exact .external live o z len fields
  | «section» live len fields => exact .section live len fields
  | sectionEmpty nil => exact .sectionEmpty nil
  | words fields len => exact .words fields len
  | element a b c d f origin => exact .element a b c d f origin
  | loan w form => exact .loan w form

theorem stored {count : Nat} (ok : Store n count ctx b m s c) : Store n count ctx b m s (inherit c) := by
  refine ⟨ok.width,by simp [inherit,ok.size],ok.fits,?_⟩
  intro i v hi mem
  obtain ⟨_,hit,kind⟩ := ok.has hi mem
  exact ⟨_,by simp [inherit,hit],typed (·+1) kind⟩

theorem raised (hit : (inherit c)[i]?.join = some (.loan result)) :
    ∃ p, c[i]?.join = some (.loan p) ∧ result = {p with depth := p.depth+1} := by
  have h := Option.join_eq_some.mp hit
  rw [inherit,Array.getElem?_map] at h
  obtain ⟨_,pos,h⟩ := Option.map_eq_some'.mp h
  obtain ⟨d,rfl,eq⟩ := Option.map_eq_some'.mp h
  cases d <;> cases eq
  exact ⟨_,Option.join_eq_some.mpr pos,rfl⟩

theorem lowered (hit : (c[i]!).map C.Objects.Machine.lower = some (.loan result)) :
    ∃ p, c[i]?.join = some (.loan p) ∧ result = {p with depth := p.depth-1} := by
  obtain ⟨d,where_,same⟩ := Option.map_eq_some'.mp hit
  cases d <;> cases same
  refine ⟨_,?_,rfl⟩
  cases h : c[i]? <;> simp [getElem!_def,h] at where_ ⊢
  exact where_

theorem initial : Frozen passed need ctx (Machine.arguments s) outer ps := by
  intro i p hit
  have h := Option.join_eq_some.mp hit
  rw [Machine.arguments,Array.getElem?_mapIdx] at h
  obtain ⟨_,_,h⟩ := Option.map_eq_some'.mp h
  obtain ⟨v,_,h⟩ := Option.bind_eq_some.mp h
  cases v <;> try cases h
  all_goals obtain ⟨_,_,no⟩ := Option.map_eq_some'.mp h; cases no

end Vive.Core.Native.ObjectC.Locals
