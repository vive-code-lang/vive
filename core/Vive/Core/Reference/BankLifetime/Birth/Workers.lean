-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Birth.Entry

namespace Vive.Core.Reference.BankLifetime
namespace Birth

open Table (Flow pair)
open Scheduler (World privateBanks)
variable {p : Checked} {f g : CheckedProc} {l r wait next : List Nat} {s : Slots} {banks : Array System.Row} {tail : Table}

theorem forked (base : World) (left : Body p f) (right : Body p g)
    (lg : Grants l (vacancies f) wait) (rg : Grants r (vacancies g) wait)
    (ls : l.length = f.decl.args.length) (rs : r.length = g.decl.args.length)
    (lbound : ∀ i ∈ l, i < banks.size) (rbound : ∀ i ∈ r, i < banks.size) (both : (l++r).Nodup) :
    let lb := privateBanks base (CallSlots.gather banks l) f.decl.locals.length
    let rb := privateBanks lb.2 (CallSlots.gather banks r) g.decl.locals.length
    let lc := frame (entrySlots f (CallSlots.gather s l)) lb.1 (pending p f 0)
    let rc := frame (entrySlots g (CallSlots.gather s r)) rb.1 (pending p g 0)
    let rest := frame (moveArgs s (l++r)) banks wait (l++r)
    Flow (pair (frame s banks wait) tail) base.nextBank
      (pair (pair lc Table.empty) (pair (pair rc Table.empty) (pair rest tail))) rb.2.nextBank := by
  let lw := (privateBanks base (CallSlots.gather banks l) f.decl.locals.length).2
  obtain ⟨unique,solo,distinct⟩ := List.pairwise_append.mp both
  have one := supplied (w := base) (skip := []) (saved := s) (wait := wait) left ls lg (single unique) lbound (by simp [Away])
    (gather_picked s l) gatherSize (by simp)
  have apart : Away r l := fun i hi hj => distinct i hj i hi rfl
  have two := supplied (w := lw) (skip := l) (saved := moveArgs s (l++r)) (wait := wait) right rs rg (single solo) rbound apart
    (gather_picked s r) gatherSize (fun i hi => by rw [Ownership.move_at,if_neg hi])
  exact ((one.trans (two.right _)).left tail).trans ordered

private theorem ignore_order (s : Slots) (bs : Array System.Row) (wait l r : List Nat) :
    frame s bs wait (l++r) = frame s bs wait (r++l) := by
  unfold frame
  congr 1
  funext i
  by_cases hl : i ∈ l <;> by_cases hr : i ∈ r <;> simp [hl,hr]

theorem merged {lb rb : Array System.Row} {xs ys : Slots} (both : (l++r).Nodup) (edge : Edge wait next (l++r))
    (left : l.length ≤ lb.size) (right : r.length ≤ rb.size) :
    let values := CallSlots.restore (CallSlots.restore s l xs) r ys
    let rows := CallSlots.restore (CallSlots.restore banks l lb) r rb
    Flow (pair (frame xs lb []) (pair (frame ys rb []) (pair (frame s banks wait (l++r)) tail))) n
      (pair (frame values rows next) tail) n := by
  obtain ⟨unique,solo,_⟩ := List.pairwise_append.mp both
  have apart : Away (l++r) next := fun i passed seen => (edge i seen).2 passed
  have al : Away l next := fun i h => apart i (List.mem_append_left _ h)
  have ar : Away r next := fun i h => apart i (List.mem_append_right _ h)
  have one := receive (n := n) (ss := s) (rs := banks) (skip := r) (single unique) al left (Retains.same xs)
  rw [ignore_order s banks next r l] at one
  have two := receive (n := n) (ss := CallSlots.restore s l xs) (rs := CallSlots.restore banks l lb) (skip := [])
    (single solo) ar right (Retains.same ys)
  have shrink := narrow (ss := s) (rs := banks) (skip := l++r) (n := n) (fun i hi => (edge i hi).1)
  have head := Flow.right (frame xs lb []) (Flow.right (frame ys rb []) (shrink.left tail))
  exact (head.trans exchange).trans (((Flow.unassoc.trans (one.left tail)).right _).trans (Flow.unassoc.trans (two.left tail)))

end Birth

end Vive.Core.Reference.BankLifetime
