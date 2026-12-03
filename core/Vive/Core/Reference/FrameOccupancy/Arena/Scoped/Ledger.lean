-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Credits

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open Linear (Kind registers role)
open FrameOccupancy.Composition (source_slot)

def cells (tags : Tags) (m : Memory) (pool : Pool) : Option Cells :=
  if tags pool.id = pool.ty then m.arenas[pool.id]? else none

theorem cells_iff : cells tags m pool = some xs ↔ Opened tags pool.ty m pool.id xs := by
  unfold cells
  split <;> rename_i h
  · exact ⟨fun hit => ⟨hit,h⟩,fun hit => hit.arena⟩
  · constructor
    · intro bad; cases bad
    · exact fun hit => (h hit.tag).elim

def reservations (xs : Option Cells) (i : Nat) := if xs.any (Linear.reserved · i) then 1 else 0

def presence (xs : Option Cells) := if xs.isSome then 1 else 0

/-- The account includes live frame slots and credits held by their caller.
    Every open store has exactly one owner. Views can alias. A reservation
    has exactly one ticket, keyed by its actual parent arena and cell index. -/
structure Ledger (tags : Tags) (m : Memory) (account : Counts) : Prop where
  valid : account .invalid = 0
  owners : ∀ pool, account (.owner pool) = presence (cells tags m pool)
  views : ∀ pool, 0 < account (.view pool) → (cells tags m pool).isSome
  tickets : ∀ pool i, account (.ticket pool i) = reservations (cells tags m pool) i

theorem Ledger.keep (h : Ledger tags m account) (same : Unchanged m n)
    (held : ∀ k, next k = account k) : Ledger tags n next := by
  rw [funext held]
  have eq : cells tags m = cells tags n := by funext pool; simp [cells,same.1]
  exact ⟨h.valid,fun pool => by rw [← eq]; exact h.owners pool,
    fun pool hit => by rw [← eq]; exact h.views pool hit,fun pool i => by rw [← eq]; exact h.tickets pool i⟩

theorem Ledger.wellFormed (h : Ledger tags m (plus (count d s) other)) (member : i ∈ registers d) :
    credit d s i ≠ some .invalid := by
  intro bad
  have bound := atMost member s .invalid
  simp [cost,unit,bad] at bound
  have valid := h.valid
  unfold plus at valid
  omega

private theorem used (member : i ∈ registers d) (hit : credit d s i = some k) :
    0 < plus (count d s) other k := by
  have bound := atMost member s k
  simp only [cost,unit,hit,↓reduceIte] at bound
  unfold plus
  omega

private theorem found {value : Value} {s : Slots} (hit : s[i]! = some value) : liveAt s i = .ok value := by
  rw [CallInventory.value_eq_join] at hit
  simp only [liveAt,hit]

theorem Ledger.view (h : Ledger tags m (plus (count d s) other)) (slot : Kind d i .view)
    (active : s[i]!.isSome) :
    ∃ id xs, Opened tags (itemType d i) m id xs ∧ liveAt s i = .ok (.reference (.opaque "destinations" id)) := by
  have valid := h.wellFormed slot.1
  obtain ⟨v,held⟩ := Option.isSome_iff_exists.mp active
  simp only [credit,slot.2,held] at valid
  cases v <;> try contradiction
  case reference x =>
    cases x <;> try contradiction
    case «opaque» label id =>
      have name : label = "destinations" := by simpa [classify] using valid
      subst label
      let pool := Pool.mk id (itemType d i)
      have hit : credit d s i = some (.view pool) := by simp [credit,slot.2,held,classify,pool]
      obtain ⟨xs,ok⟩ := Option.isSome_iff_exists.mp (h.views pool (used slot.1 hit))
      exact ⟨id,xs,cells_iff.mp ok,found held⟩

theorem Ledger.owner (h : Ledger tags m (plus (count d s) other)) (slot : Kind d i .pool)
    (active : s[i]!.isSome) :
    ∃ id xs, Opened tags (itemType d i) m id xs ∧ liveAt s i = .ok (.opaque "destinations" id) := by
  have valid := h.wellFormed slot.1
  obtain ⟨v,held⟩ := Option.isSome_iff_exists.mp active
  simp only [credit,slot.2,held] at valid
  cases v <;> try contradiction
  case «opaque» label id =>
    have name : label = "destinations" := by simpa [classify] using valid
    subst label
    let pool := Pool.mk id (itemType d i)
    have hit : credit d s i = some (.owner pool) := by simp [credit,slot.2,held,classify,pool]
    have pos := used (other := other) slot.1 hit
    rw [h.owners] at pos
    cases open_ : cells tags m pool with
    | none => simp [presence,open_] at pos
    | some xs => exact ⟨id,xs,cells_iff.mp open_,found held⟩

variable {id : Nat}

theorem ticket_credit (slot : Kind d i .ticket) (source : parent d i = some j)
    (parent_ : liveAt s j = .ok (.reference (.opaque "destinations" id)))
    (held : s[i]! = some (.word w)) :
    credit d s i = some (.ticket ⟨id,itemType d i⟩ w.toNat) := by
  simp [credit,slot.2,held,anchor,source,source_slot parent_,classify]

theorem Ledger.ticket (h : Ledger tags m (plus (count d s) other)) (slot : Kind d i .ticket)
    (active : s[i]!.isSome) (source : parent d i = some j)
    (lookup : Opened tags (itemType d i) m id xs)
    (parent_ : liveAt s j = .ok (.reference (.opaque "destinations" id))) :
    Ticket s j i id xs := by
  have valid := h.wellFormed slot.1
  obtain ⟨v,held⟩ := Option.isSome_iff_exists.mp active
  simp only [credit,slot.2,held] at valid
  cases v <;> try contradiction
  case word w =>
    have pos := used (other := other) slot.1 (ticket_credit slot source parent_ held)
    have open_ := (cells_iff (pool := ⟨id,itemType d i⟩)).mpr lookup
    rw [h.tickets,open_] at pos
    change 0 < (if Linear.reserved xs w.toNat then 1 else 0) at pos
    split at pos <;> try omega
    rename_i pending
    unfold Linear.reserved at pending
    split at pending <;> first | exact ⟨parent_,w,held,by assumption⟩ | contradiction

theorem Ledger.closedOver (h : Ledger tags m (plus (count d s) other))
    (parked : ∀ j ∈ xs, s[j]! = none) : ClosedOver d s xs := by
  intro i member live j par passed
  have malformed := h.wellFormed (List.mem_filter.mp member).1
  have kind : role d i = some .ticket := by
    unfold parent at par; dsimp only at par
    split at par <;> try contradiction
    split at par <;> simp_all
  simp only [credit,kind,anchor,par,Option.bind_some,parked j passed] at malformed
  cases value : s[i]! <;> simp_all [classify]

theorem credit_exists (member : i ∈ registers d) (hit : credit d s i = some k) : 0 < count d s k :=
  used (other := nothing) member hit

theorem view_credit (slot : Kind d i .view) (held : liveAt s i = .ok (.reference (.opaque "destinations" id))) :
    credit d s i = some (.view ⟨id,itemType d i⟩) := by simp [credit,slot.2,source_slot held,classify]

theorem owner_credit (slot : Kind d i .pool) (held : liveAt s i = .ok (.opaque "destinations" id)) :
    credit d s i = some (.owner ⟨id,itemType d i⟩) := by simp [credit,slot.2,source_slot held,classify]

end Vive.Core.Reference.Ownership.Arena.Scoped
