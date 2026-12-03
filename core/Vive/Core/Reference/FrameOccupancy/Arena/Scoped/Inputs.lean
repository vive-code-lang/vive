-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Context

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (registers)

private def width (xs : Option Cells) := xs.elim 0 Array.size

private theorem beyond (past : width xs ≤ i) : reservations xs i = 0 := by
  cases xs with
  | none => rfl
  | some xs =>
    change xs.size ≤ i at past
    simp [reservations,Linear.reserved,Array.getElem?_eq_none past]

/-- The implicit caller keeps every owner and reservation absent from the
    entry slots. Additional aliased caller views require no ticket credit. -/
def remainder (tags : Tags) (d : Proc) (args : Slots) (m : Memory) : Counts
  | .owner pool => presence (cells tags m pool) - count d args (.owner pool)
  | .ticket pool i => reservations (cells tags m pool) i - count d args (.ticket pool i)
  | _ => 0

def Allowed (tags : Tags) (m : Memory) (f : Counts) : Credit → Prop
  | .invalid => False
  | .owner pool => f (.owner pool) ≤ presence (cells tags m pool) ∧
      ∀ i : Fin (width (cells tags m pool)), reservations (cells tags m pool) i ≤ f (.ticket pool i)
  | .view pool => (cells tags m pool).isSome
  | .ticket pool i => f (.ticket pool i) ≤ reservations (cells tags m pool) i

instance : Decidable (Allowed tags m f k) := by cases k <;> unfold Allowed <;> infer_instance

/-- A finite condition on the public entry. Every view names an open
    arena of the declared type. A ticket owns a unique reservation in
    its parent's arena. Taking an owner takes all that arena's tickets. -/
def Available (tags : Tags) (d : Proc) (args : Slots) (m : Memory) :=
  ∀ i ∈ registers d, (credit d args i).all (fun k => decide (Allowed tags m (count d args) k))

instance : Decidable (Available tags d args m) := by unfold Available; infer_instance

theorem Available.credit (h : Available tags d args m) (active : 0 < count d args k) :
    Allowed tags m (count d args) k := by
  apply Classical.byContradiction
  intro bad
  have zero : count d args k = 0 := by
    apply weight.zero
    intro i member
    unfold cost unit
    split
    · rename_i held
      have ok := h i member
      simp [held,bad] at ok
    · rfl
  omega

theorem Available.ownership (h : Available tags d args m) (p) :
    count d args (.owner p) ≤ presence (cells tags m p) := by
  by_cases owns : 0 < count d args (.owner p)
  · exact (h.credit owns).1
  · omega

theorem Available.reservation (h : Available tags d args m) (p i) :
    count d args (.ticket p i) ≤ reservations (cells tags m p) i := by
  by_cases has : 0 < count d args (.ticket p i)
  · exact h.credit has
  · omega

theorem Available.allTickets (h : Available tags d args m) (owns : 0 < count d args (.owner p)) (i) :
    reservations (cells tags m p) i ≤ count d args (.ticket p i) := by
  by_cases inside : i < width (cells tags m p)
  · exact (h.credit owns).2 ⟨i,inside⟩
  · rw [beyond (by omega)]; exact Nat.zero_le _

theorem Available.initial (h : Available tags d args m) : Initial tags d args m (remainder tags d args m) := by
  constructor
  · constructor
    · change count d args .invalid = 0
      by_cases valid : count d args .invalid = 0
      · exact valid
      · exact (h.credit (Nat.pos_of_ne_zero valid)).elim
    · intro p
      have legal := h.ownership p
      simp only [plus,remainder]
      omega
    · intro p pos
      exact h.credit (k := .view p) pos
    · intro p i
      have legal := h.reservation p i
      simp only [plus,remainder]
      omega
  · intro p local_
    refine ⟨rfl,fun i => ?_⟩
    simp only [remainder] at local_ ⊢
    by_cases owns : 0 < count d args (.owner p)
    · have := h.allTickets owns i
      omega
    · have zero : presence (cells tags m p) = 0 := by omega
      cases found : cells tags m p
      · simp [reservations]
      · simp [found,presence] at zero

theorem Initial.available (valid : Initial tags d args m other) : Available tags d args m := by
  obtain ⟨ledger,backed⟩ := valid
  intro i member
  cases held : credit d args i
  · rfl
  rename_i k
  simp only [Option.all_some,decide_eq_true_eq]
  have positive := credit_exists member held
  cases k with
  | invalid => exact (ledger.wellFormed member held).elim
  | owner pool =>
    have eq := ledger.owners pool
    have clean := ledger.surroundings backed positive
    unfold plus at eq
    refine ⟨by omega,fun j => ?_⟩
    rw [←ledger.tickets,plus,clean.ticket,Nat.add_zero]
    exact Nat.le_refl _
  | view pool => exact ledger.views _ (Nat.lt_of_lt_of_le positive (Nat.le_add_right ..))
  | ticket p index =>
    have eq := ledger.tickets p index
    unfold plus at eq
    unfold Allowed
    omega

theorem available_iff : Available tags d args m ↔ ∃ external, Initial tags d args m external :=
  ⟨fun h => ⟨_,h.initial⟩,fun ⟨_,valid⟩ => valid.available⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
