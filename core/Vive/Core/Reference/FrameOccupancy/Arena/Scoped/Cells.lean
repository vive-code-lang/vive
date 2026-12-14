-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Ledger

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open FrameOccupancy.Composition (source_slot)
open Linear (Kind role)

variable {id : Nat} {s : Slots}

theorem cells_insert (tagged : tags pool.id = pool.ty) (m : Memory) (xs : Cells) (p : Pool) :
    cells tags {m with arenas := m.arenas.insert pool.id xs} p =
      if p = pool then some xs else cells tags m p := by
  obtain ⟨j,t⟩ := pool
  obtain ⟨i,u⟩ := p
  change tags j = t at tagged
  by_cases eq : j = i
  · subst i
    by_cases same : t = u
    · simp [cells,tagged,same]
    · simp [cells,tagged,same,Ne.symm same]
  · simp [cells,Std.HashMap.getElem?_insert,eq,Ne.symm eq]

private theorem Ledger.replace (h : Ledger tags m f) (lookup : cells tags m pool = some xs)
    (same : ∀ k, k ≠ .ticket pool i → g k = f k)
    (precise : g (.ticket pool i) = reservations (some ys) i)
    (rest : ∀ j, j ≠ i → reservations (some ys) j = reservations (some xs) j) :
    Ledger tags {m with arenas := m.arenas.insert pool.id ys} g := by
  have terrain := cells_insert (cells_iff.mp lookup).tag m ys
  refine ⟨(same _ (by simp)).trans h.valid,?_,?_,?_⟩
  · intro p
    rw [same _ (by simp),h.owners,terrain]
    split <;> simp_all [presence]
  · intro p bound
    rw [terrain]
    split
    · rfl
    · exact h.views _ (by rw [← same _ (by simp)]; exact bound)
  · intro p j
    rw [terrain]
    by_cases eq : p = pool
    · subst p
      rw [if_pos rfl]
      by_cases eq : j = i
      · subst j; exact precise
      rw [same _ (by simp [eq]),h.tickets,lookup,rest _ eq]
    rw [if_neg eq,same _ (by simp [eq]),h.tickets]

private theorem claim_cost (hit : Destination.claim? xs i = some ys) :
    reservations (some xs) i = 0 ∧ reservations (some ys) i = 1 ∧
    ∀ j, j ≠ i → reservations (some ys) j = reservations (some xs) j := by
  obtain ⟨old,new⟩ := Destination.reserved hit
  refine ⟨by simp [reservations,Linear.reserved,old],by simp [reservations,Linear.reserved,new],?_⟩
  intro j apart
  unfold Destination.claim? at hit
  split at hit <;> try contradiction
  cases Option.some.inj hit
  simp [reservations,Linear.reserved,Ne.symm apart]

private theorem settle_cost {i : Nat} (held : xs[i]? = some .reserved) (v : Option Value) :
    let ys := Destination.settle xs i v
    reservations (some xs) i = 1 ∧ reservations (some ys) i = 0 ∧
    ∀ j, j ≠ i → reservations (some ys) j = reservations (some xs) j := by
  have bound := (Array.getElem?_eq_some_iff.mp held).1
  refine ⟨by simp [reservations,Linear.reserved,held],?_,?_⟩
  · cases v <;> simp [reservations,Linear.reserved,Destination.settle,bound]
  · intro j apart
    simp [reservations,Linear.reserved,Destination.settle_other (Ne.symm apart)]

theorem Ledger.claim (h : Ledger tags m f) (lookup : cells tags m pool = some xs)
    (claim : Destination.claim? xs i = some ys) (change_ : Adds f g (.ticket pool i)) :
    Ledger tags {m with arenas := m.arenas.insert pool.id ys} g := by
  obtain ⟨before,after,elsewhere⟩ := claim_cost claim
  apply h.replace lookup (fun _ => change_.other) _ elsewhere
  rw [after,change_.more,h.tickets,lookup,before]

theorem Ledger.settle (h : Ledger tags m f) (lookup : cells tags m pool = some xs)
    (reserved : xs[i]? = some .reserved) (value : Option Value) (change_ : Adds g f (.ticket pool i)) :
    Ledger tags {m with arenas := m.arenas.insert pool.id (Destination.settle xs i value)} g := by
  obtain ⟨before,after,elsewhere⟩ := settle_cost reserved value
  apply h.replace lookup (fun _ away => (change_.other away).symm) _ elsewhere
  have init := change_.more
  rw [h.tickets,lookup,before] at init
  rw [after]
  omega

theorem putTicket (slot : Kind d i .ticket) (room : i < s.size) (empty : s[i]! = none)
    (src : parent d i = some j) (held : liveAt s j = .ok (.reference (.opaque "destinations" id))) (w : UInt64) :
    Adds (count d s) (count d (s.set! i (some (.word w)))) (.ticket ⟨id,itemType d i⟩ w.toNat) := by
  have apart : i ≠ j := by intro eq; subst j; have := (parent_view src).2; simp [slot.2] at this
  apply issueCredit slot.1 (Detached.ofRole (by simp [slot.2])) empty
  simp only [credit,slot.2,anchor,src,Option.some_bind,Slots.set_other apart,source_slot held,Slots.set_here room,classify,↓reduceIte]

theorem dropTicket (slot : Kind d i .ticket) (src : parent d i = some j)
    (held : liveAt s j = .ok (.reference (.opaque "destinations" id))) (ticket : s[i]! = some (.word w)) :
    Adds (count d (s.set! i none)) (count d s) (.ticket ⟨id,itemType d i⟩ w.toNat) :=
  clearCredit slot.1 (Detached.ofRole (by simp [slot.2])) (ticket_credit slot src held ticket)

end Vive.Core.Reference.Ownership.Arena.Scoped
