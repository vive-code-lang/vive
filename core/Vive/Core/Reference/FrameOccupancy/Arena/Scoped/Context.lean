-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Ledger

namespace Vive.Core.Reference.Ownership.Arena.Scoped
/-- No borrow or reservation in this part of the task tree refers to the pool. -/
structure Quiet (credits : Counts) (p : Pool) : Prop where
  view : credits (.view p) = 0
  ticket : ∀ i, credits (.ticket p i) = 0

/-- If the caller retains a view or a ticket, it also retains the owner.
    Thus transferring an owner leaves no borrow parked outside the callee. -/
def Backed (credits : Counts) := ∀ p, credits (.owner p) = 0 → Quiet credits p

def Initial (tags : Tags) (d : Proc) (args : Slots) (m : Memory) (exterior : Counts) :=
  Ledger tags m (plus (count d args) exterior) ∧ Backed exterior

/-- A single instruction can acquire a loan only from a pool or view it holds. -/
def Local (before after : Counts) :=
  ∀ p, before (.owner p) = 0 → Quiet before p → Quiet after p

def Below (part whole : Counts) := ∀ k, part k ≤ whole k

/-- A sibling can step while a call is suspended. Every exterior of a
    suspended activation in the other subtree must remain backed. -/
def Shift (before after room : Counts) :=
  ∀ part, Below part room → Backed (plus before part) → Backed (plus after part)

theorem plus_assoc (f g h : Counts) : plus (plus f g) h = plus f (plus g h) :=
  funext fun _ => Nat.add_assoc _ _ _

theorem plus_comm (f g : Counts) : plus f g = plus g f := funext fun _ => Nat.add_comm _ _

@[simp] theorem plus_nothing (f : Counts) : plus f nothing = f := rfl
@[simp] theorem nothing_plus (f : Counts) : plus nothing f = f := by rw [plus_comm,plus_nothing]

theorem Below.trans (h : Below a b) (g : Below b c) : Below a c := fun k => Nat.le_trans (h k) (g k)
theorem Below.left (f g : Counts) : Below f (plus f g) := fun _ => Nat.le_add_right ..
theorem Below.right (f g : Counts) : Below g (plus f g) := fun _ => Nat.le_add_left ..
theorem Below.add (h : Below a b) (g : Below c d) : Below (plus a c) (plus b d) :=
  fun k => Nat.add_le_add (h k) (g k)

theorem Quiet.part (valid : Quiet f p) (le : Below g f) : Quiet g p :=
  ⟨Nat.eq_zero_of_le_zero (valid.view ▸ le _),fun i => Nat.eq_zero_of_le_zero (valid.ticket i ▸ le _)⟩

theorem Quiet.add (a : Quiet f p) (b : Quiet g p) : Quiet (plus f g) p :=
  ⟨by simp [plus,a.view,b.view],fun i => by simp [plus,a.ticket i,b.ticket i]⟩

theorem Ledger.unique (h : Ledger tags m f) (pool) : f (.owner pool) ≤ 1 := by
  rw [h.owners]
  unfold presence
  split <;> omega

theorem Ledger.backed (h : Ledger tags m f) : Backed f := by
  intro pool empty
  have missing : cells tags m pool = none := by
    rw [h.owners] at empty
    cases val : cells tags m pool <;> simp_all [presence]
  refine ⟨?_,fun i => by simp [h.tickets,missing,reservations]⟩
  by_cases nonzero : f (.view pool) = 0
  · exact nonzero
  have := h.views pool (Nat.pos_of_ne_zero nonzero)
  simp [missing] at this

theorem Backed.add (a : Backed f) (b : Backed g) : Backed (plus f g) := by
  intro p h
  obtain ⟨l,r⟩ := Nat.add_eq_zero_iff.mp h
  exact (a _ l).add (b _ r)

theorem Local.same : Local f f := fun _ _ h => h

theorem Local.extend (h : Local f g) (side) : Local (plus f side) (plus g side) := by
  intro pool empty quiet
  exact (h pool (Nat.add_eq_zero_iff.mp empty).1 (quiet.part (.left _ _))).add (quiet.part (.right _ _))

theorem Local.shift (h : Local f g) (before : Ledger tags m (plus f exterior))
    (after : Ledger tags' n (plus g exterior)) : Shift f g exterior := by
  intro part le backed pool empty
  obtain ⟨owned,rest⟩ := Nat.add_eq_zero_iff.mp empty
  by_cases old : f (.owner pool) = 0
  · apply h.extend part pool (by simp [plus,old,rest])
    exact backed pool (by simp [plus,old,rest])
  have outside : exterior (.owner pool) = 0 := by
    have bound := before.unique pool
    unfold plus at bound
    omega
  have quiet := after.backed pool (by simp [plus,owned,outside])
  exact quiet.part (.add (fun _ => Nat.le_refl _) le)

theorem Shift.narrow {f g room part : Counts} (h : Shift f g room) (smaller : Below part room) : Shift f g part :=
  fun _ hit => h _ (hit.trans smaller)

theorem Shift.extend {f g fixed room : Counts} (h : Shift f g (plus fixed room)) : Shift (plus f fixed) (plus g fixed) room := by
  intro part le
  rw [plus_assoc,plus_assoc]
  exact h _ (.add (fun _ => Nat.le_refl _) le)

theorem Shift.backed {f g room : Counts} (h : Shift f g room) (valid : Backed f) : Backed g :=
  h nothing (fun _ => Nat.zero_le _) valid

theorem Ledger.exterior (h : Ledger tags m (plus (plus active parked) outer)) (known : Backed outer)
    (apart : ∀ pool, active (.owner pool) ≠ 0 → Quiet parked pool) : Backed (plus parked outer) := by
  intro pool empty
  by_cases owns : active (.owner pool) = 0
  · rw [plus_assoc] at h
    have quiet := h.backed pool (by simp only [plus,owns,Nat.zero_add]; exact empty)
    exact quiet.part (.right _ _)
  exact (apart _ owns).add (known _ (Nat.add_eq_zero_iff.mp empty).2)

def Credit.borrow : Credit → Option Pool
  | .view p | .ticket p _ => some p
  | _ => none

def Supports (f : Counts) (p : Pool) := 0 < f (.owner p) ∨ 0 < f (.view p)

theorem Adds.local_ (h : Adds f g k) (issued : ∀ p, k.borrow = some p → Supports f p) : Local f g := by
  intro p absent quiet
  have no : k.borrow ≠ some p := by
    intro eq
    rcases issued p eq with own | view
    · omega
    · have := quiet.view; omega
  constructor
  · exact (h.other (by rintro rfl; exact no rfl)).trans quiet.view
  · intro i
    exact (h.other (by rintro rfl; exact no rfl)).trans (quiet.ticket i)

theorem Adds.fewer (h : Adds g f k) : Local f g :=
  fun _ _ quiet => quiet.part (fun i => by rw [h i]; omega)

theorem Ledger.surroundings (h : Ledger tags m (plus f other)) (backed : Backed other)
    (own : 0 < f (.owner pool)) : Quiet other pool := by
  apply backed
  have single := h.unique pool
  unfold plus at single
  omega

theorem Ledger.noReservations (h : Ledger tags m f) (open_ : cells tags m pool = some xs)
    (quiet : Quiet f pool) : .reserved ∉ xs := by
  intro used
  obtain ⟨i,at_⟩ := Array.mem_iff_getElem?.mp used
  have := h.tickets pool i
  simp [quiet.ticket,open_,reservations,Linear.reserved,at_] at this

end Vive.Core.Reference.Ownership.Arena.Scoped
