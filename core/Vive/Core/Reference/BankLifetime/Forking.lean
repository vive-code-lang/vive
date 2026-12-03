-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Private

namespace Vive.Core.Reference.BankLifetime
open Table (Flow frame pair)
open Scheduler (World privateBanks)

private theorem ordered {a b c d : Table} :
    Flow (pair (pair a (pair b c)) d) n (pair (pair a Table.empty) (pair (pair b Table.empty) (pair c d))) n :=
  Flow.assoc.trans (Flow.pad.join (Flow.assoc.trans (Flow.pad.left _)))

private theorem exchange {a b c : Table} : Flow (pair a (pair b c)) n (pair b (pair a c)) n :=
  Flow.unassoc.trans ((Flow.swap.left _).trans Flow.assoc)

private theorem gather_picked (ss : Slots) (ids : List Nat) : Picked ss ids (CallSlots.gather ss ids) := by
  intro j i sel
  have at_ := collected (s := ss) sel
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,at_,Grows.same]

variable {l r : List Nat} {s : Slots} {banks : Array System.Row} {tail : Table}

/-- A fork transfers two disjoint sets of bank positions. Their private
    names come from consecutive intervals of the shared allocator. -/
theorem forked (base : World) (f g : CheckedProc)
    (left : Passable banks.size l) (right : Passable banks.size r) (both : (l++r).Nodup) :
    let lb := privateBanks base (CallSlots.gather banks l) f.decl.locals.length
    let rb := privateBanks lb.2 (CallSlots.gather banks r) g.decl.locals.length
    let lc := frame (entrySlots f (CallSlots.gather s l)) lb.1
    let rc := frame (entrySlots g (CallSlots.gather s r)) rb.1
    let rest := frame (moveArgs s (l++r)) banks (l++r)
    Flow (pair (frame s banks) tail) base.nextBank
      (pair (pair lc Table.empty) (pair (pair rc Table.empty) (pair rest tail))) rb.2.nextBank := by
  let lw := (privateBanks base (CallSlots.gather banks l) f.decl.locals.length).2
  have one := supplied (w := base) (hidden := []) (saved := s) f left (by simp) (gather_picked s l) gatherSize (by simp)
  have apart : ∀ i ∈ r, i ∉ l := fun i hi hj => (List.pairwise_append.mp both).2.2 i hj i hi rfl
  have two := supplied (w := lw) (hidden := l) (saved := moveArgs s (l++r)) g right apart (gather_picked s r)
    gatherSize (fun i hi => by rw [Ownership.move_at,if_neg hi])
  exact ((one.trans (two.right _)).left tail).trans ordered

private theorem ignore_order (s : Slots) (bs : Array System.Row) (l r : List Nat) :
    frame s bs (l++r) = frame s bs (r++l) := by
  unfold frame
  congr 1
  funext i
  by_cases hl : i ∈ l <;> by_cases hr : i ∈ r <;> simp [hl,hr]

/-- The caller reinstalls both sets of returned positions from the
    children that actually held them, preserving every bank's history. -/
theorem merged {lb rb : Array System.Row} {xs ys : Slots} (both : (l++r).Nodup)
    (left : l.length ≤ lb.size) (right : r.length ≤ rb.size) :
    let values := CallSlots.restore (CallSlots.restore s l xs) r ys
    let rows := CallSlots.restore (CallSlots.restore banks l lb) r rb
    Flow (pair (frame xs lb) (pair (frame ys rb) (pair (frame s banks (l++r)) tail))) n
      (pair (frame values rows) tail) n := by
  obtain ⟨unique,solo,_⟩ := List.pairwise_append.mp both
  have one := receive (n := n) (ss := s) (rs := banks) (skip := r) unique left (Retains.same xs)
  rw [ignore_order s banks r l] at one
  have two := receive (n := n) (ss := CallSlots.restore s l xs) (rs := CallSlots.restore banks l lb) (skip := [])
    solo right (Retains.same ys)
  exact exchange.trans (((Flow.unassoc.trans (one.left tail)).right _).trans (Flow.unassoc.trans (two.left tail)))

end Vive.Core.Reference.BankLifetime
