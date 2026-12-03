-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Context
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Cells

namespace Vive.Core.Reference.Ownership.Arena.Scoped
/-- Fresh arenas can have distinct element types. Extending the type
    assignment at allocation leaves every previously issued ID alone. -/
structure Extends (m : Memory) (tags : Tags) (n : Memory) (later : Tags) : Prop where
  next : m.nextArena ≤ n.nextArena
  issued : ∀ i < m.nextArena, later i = tags i

theorem Extends.same (next : m.nextArena = n.nextArena) : Extends m tags n tags :=
  ⟨Nat.le_of_eq next, fun _ _ => rfl⟩

theorem Extends.trans (first : Extends m tags n mid) (second : Extends n mid r later) : Extends m tags r later :=
  ⟨Nat.le_trans first.next second.next, fun i bound =>
    (second.issued _ (Nat.lt_of_lt_of_le bound first.next)).trans (first.issued i bound)⟩

def issue (tags : Tags) (pool : Pool) (i : Nat) := if i = pool.id then pool.ty else tags i

theorem Extends.issue (issued : m.nextArena ≤ n.nextArena) (ty : Ty) :
    Extends m tags n (Scoped.issue tags ⟨m.nextArena,ty⟩) :=
  ⟨issued,fun _ lt => if_neg (Nat.ne_of_lt lt)⟩

theorem Extends.valid (h : Extends m tags n later) (was : Valid rs tags m) : Valid rs later m := by
  intro id xs lookup
  obtain ⟨bound,shape⟩ := was id xs lookup
  rw [h.issued id bound]
  exact ⟨bound,shape⟩

theorem Extends.cells (h : Extends m tags n later) (was : Valid rs tags m) (p : Pool) :
    Scoped.cells later m p = Scoped.cells tags m p := by
  unfold Scoped.cells
  cases val : m.arenas[p.id]? with
  | none => simp
  | some xs => rw [h.issued _ (was _ xs val).1]

theorem Extends.ledger (h : Extends m tags n later) (was : Valid rs tags m) (rights : Ledger tags m account) :
    Ledger later m account :=
  ⟨rights.valid, fun p => by rw [h.cells was]; exact rights.owners p,
    fun p hit => by rw [h.cells was]; exact rights.views p hit,
    fun p i => by rw [h.cells was]; exact rights.tickets p i⟩

theorem Extends.opened {id : Nat} (h : Extends m tags n later) (was : Valid rs tags m)
    (hit : Opened tags t m id pool) : Opened later t m id pool :=
  ⟨hit.arena, (h.issued id (was _ _ hit.arena).1).trans hit.tag⟩

theorem Extends.requires (h : Extends m tags n later) (was : Valid rs tags m)
    (access : Requires tags f m) : Requires later f m := by
  intro op y no site
  cases access op y no site with
  | prepare => exact .prepare
  | claim hit view => exact .claim (h.opened was hit) view
  | fill hit ticket => exact .fill (h.opened was hit) ticket
  | cancel hit ticket => exact .cancel (h.opened was hit) ticket
  | finish hit owner ready => exact .finish (h.opened was hit) owner ready

theorem Extends.needs (h : Extends m tags n later) (was : Valid rs tags m)
    (access : Needs tags m task) : Needs later m task := by
  induction task with
  | active => exact h.requires was access
  | returned => trivial
  | joining _ _ _ _ _ left right => exact ⟨left access.1,right access.2⟩

end Vive.Core.Reference.Ownership.Arena.Scoped
