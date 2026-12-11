-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Pools
import Vive.Core.Reference.FrameOccupancy.Arena.Scoped.Check

namespace Vive.Core.Reference.Ownership.Arena.Scoped
open FrameOccupancy.Composition (Matches Facts Fact)
open Linear (Kind role registers Present)

variable {s : Slots}

theorem present (seen : Matches rs args row s) (live : Present row i) : s[i]!.isSome :=
  Fact.occupied (seen.slot i) live

theorem spare {i : Nat} (seen : Matches rs args row s) (gone : row[i]! = .vacant) : s[i]! = none := by
  have held := seen.slot i
  rw [gone] at held
  exact held

theorem Settled.empty (h : Settled d (registers d) row ty) (seen : Matches rs args row s) :
    NoBorrows d s ty := fun i member type_ kind => spare seen (h i member type_ kind)

private theorem elem_type (kind : Kind d i .ticket ∨ Kind d i .pool) :
    (match (Check.slotAt d i).ty with
    | .destination t | .destinations t => t
    | _ => .word) = itemType d i := by
  have role_ : role d i = some .ticket ∨ role d i = some .pool := kind.imp And.right And.right
  unfold role Linear.operand? at role_
  unfold itemType Linear.operand?
  split at role_ <;> simp_all

theorem Bound.view (hit : Bound d row j i) (seen : Matches rs args row s)
    (h : Ledger tags m (plus (count d s) other)) :
    ∃ id xs, Opened tags (itemType d i) m id xs ∧ liveAt s j = .ok (.reference (.opaque "destinations" id)) := by
  rw [hit.2.2.2.2]
  exact h.view hit.1 (present seen hit.2.1)

theorem Bound.ticket (hit : Bound d row j i) (seen : Matches rs args row s)
    (h : Ledger tags m (plus (count d s) other)) (live : Present row i) :
    ∃ id xs, Opened tags (itemType d i) m id xs ∧ Ticket s j i id xs := by
  obtain ⟨id,xs,lookup,view⟩ := hit.view seen h
  exact ⟨id,xs,lookup,h.ticket hit.2.2.1 (present seen live) hit.2.2.2.1 lookup view⟩

theorem Ledger.closing (h : Ledger tags m (plus (count d s) other)) (exterior : Backed other)
    (seen : Matches rs args row s) (ok : OperationOK d row (.finish dst i)) :
    ∃ id xs, Opened tags (itemType d i) m id xs ∧ liveAt s i = .ok (.opaque "destinations" id) ∧
      Quiet (plus (count d s) other) ⟨id,itemType d i⟩ := by
  obtain ⟨owner,live,settled,_⟩ := ok
  obtain ⟨id,xs,lookup,owned⟩ := h.owner owner (present seen live)
  let pool := Pool.mk id (itemType d i)
  have here : 0 < count d s (.owner pool) := credit_exists owner.1 (owner_credit owner owned)
  exact ⟨id,xs,lookup,owned,(settled.empty seen).quiet.add (h.surroundings exterior here)⟩

theorem Ledger.access (h : Ledger tags m (plus (count d s) other)) (exterior : Backed other)
    (seen : Matches rs args row s) (ok : OperationOK d row op) : Access tags (element d op) s m op := by
  cases op with
  | prepare => exact .prepare
  | finish dst i =>
    obtain ⟨id,xs,lookup,root,quiet⟩ := h.closing exterior seen ok
    have clear := h.noReservations ((cells_iff (pool := ⟨id,itemType d i⟩)).mpr lookup) quiet
    rw [show element d (.finish dst i) = itemType d i from elem_type (.inr ok.1)]
    exact .finish lookup root clear
  | claim ticket view index =>
    obtain ⟨_,_,lookup,owned⟩ := ok.1.view seen h
    rw [show element d (.claim ticket view index) = itemType d ticket from elem_type (.inl ok.1.2.2.1)]
    exact .claim lookup owned
  | fill view ticket item =>
    obtain ⟨_,_,lookup,held⟩ := ok.1.ticket seen h ok.2.1
    rw [show element d (.fill view ticket item) = itemType d ticket from elem_type (.inl ok.1.2.2.1)]
    exact .fill lookup held
  | cancel view ticket =>
    obtain ⟨_,_,lookup,held⟩ := ok.1.ticket seen h ok.2
    rw [show element d (.cancel view ticket) = itemType d ticket from elem_type (.inl ok.1.2.2.1)]
    exact .cancel lookup held

theorem closedOver (seen : Matches rs args row s)
    (closed : ∀ j ∈ Linear.outside d xs, (parent d j).any xs.contains → row[j]! = .vacant) :
    ClosedOver d s xs := fun i hit held j named passed => held (spare seen (closed _ hit (by simp [named,passed])))

end Vive.Core.Reference.Ownership.Arena.Scoped
