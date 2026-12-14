-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapDisjoint.Shape

/-! The final table puts each replacement together with the original
    key and cached hash in its saved bucket. All other buckets agree. -/
namespace Vive.Core.Reference.Library.MapDisjoint.Batch
open Sparse.Occupancy
variable {x y : Batch} {i : Nat} {t : Ticket} {v : Value}

structure Restored (x y : Batch) : Prop where
  empty : total y.keys=0 ∧ total y.values=0
  layout : y.mask=x.mask ∧ y.cells.size=x.cells.size
  count : total y.cells=total x.cells+total x.keys
  placed : ∀ i t v, x.ticket i=some t → x.replacement i=some v →
    y.cells[t.pos.toNat]?=some (some (t.pair v).bucket)
  untouched : ∀ j, (∀ i t, x.ticket i=some t → t.pos.toNat≠j) → y.cells[j]?=x.cells[j]?

theorem Ready.done (s : x.Ready x.keys.size) : x.Restored x := by
  refine ⟨s.empty,⟨rfl,rfl⟩,by rw [s.empty.1,Nat.add_zero],?_,fun _ _ => rfl⟩
  intro j t v hit _
  rw [s.consumed j (bound hit)] at hit
  contradiction

theorem Restored.before (s : x.Valid) (a : x.ticket i=some t) (b : x.replacement i=some v)
    (h : (x.install i t v).Restored y) : x.Restored y where
  empty := h.empty
  layout := by simpa [install,Array.set!_eq_setIfInBounds] using h.layout
  count := by
    have plus := add (s.vacancy i t a) (t.pair v).bucket
    have minus := remove (inside a)
    have c := h.count
    simp only [install] at c
    omega
  placed j u w hit read := by
    by_cases same : i=j
    · subst j
      cases Option.some.inj (a.symm.trans hit)
      cases Option.some.inj (b.symm.trans read)
      rw [h.untouched t.pos.toNat (by
        intro k r later
        obtain ⟨ne,known⟩ := remaining a later
        exact Ne.symm (s.apart a known ne))]
      have lt := (Array.getElem?_eq_some_iff.mp (s.vacancy i t a)).1
      simp [install,Array.set!_eq_setIfInBounds,lt]
    · exact h.placed j u w ((kept same).1.trans hit) ((kept same).2.trans read)
  untouched j others := by
    rw [h.untouched j (fun k u hit => others k u (remaining a hit).2),unchanged (others i t a)]

theorem Ready.refilled (s : x.Ready i) (n : Nat) (end_ : i+n=x.keys.size) :
    x.Restored (x.refill i n) := by
  induction n generalizing x i with
  | zero => simpa [refill] using Ready.done (x:=x) ((show i=x.keys.size from end_) ▸ s)
  | succ n ih =>
    rw [refill]
    cases e : x.ticket i with
    | none =>
      simp only [next,e]
      exact ih (s.skip e) (by omega)
    | some t =>
      obtain ⟨v,h⟩ := supplied s.aligned e
      simp only [next,e,h]
      exact (ih (s.install e h) (by rw [width];omega)).before s.valid e h

theorem restores (ok : x.Valid) (accept : x.aligned) : x.Restored (x.refill 0 x.keys.size) :=
  Ready.refilled ⟨ok,accept,fun _ h => (Nat.not_lt_zero _ h).elim⟩ _ (Nat.zero_add _)

end Vive.Core.Reference.Library.MapDisjoint.Batch
