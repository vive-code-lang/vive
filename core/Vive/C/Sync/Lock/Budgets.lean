-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Run

/-! A physical interaction consumes exactly one unit of the enclosing request budget. Once the caller has returned, any larger budget gives the same outcome. A returned invocation carries the exact sequence of physical effects at each reached request and has sufficient budget for its entire journal. -/
namespace Vive.C.Sync.Lock

open Callback.Workers (Program)
namespace Engine

variable {m : Engine W V UInt64 α} {h : Heap α} {s : Native.Head W V} {p : Program} {service : Service α}
    {out : Outcome W V α}

private theorem finished (stop : finish h s = some out) : m.consume size p n header text service i s h k = some out := by
  cases k
  · exact stop
  · rw [consume,stop]; rfl

private theorem continues (off : finish h s = none) (sent : m.step size p n header text service i s h = some one)
    (rest : m.consume size p n header text service (i+1) one.next one.heap k = some tail) :
    m.consume size p n header text service i s h (k+1) = some (tail.before one) := by
  rw [consume,off,sent]
  simp [rest]

private theorem previous (off : finish h s = none) (done_ : m.consume size p n header text service i s h (k+1) = some out) :
    ∃ one tail, m.step size p n header text service i s h = some one ∧
      m.consume size p n header text service (i+1) one.next one.heap k = some tail ∧ out = tail.before one := by
  rw [consume,off] at done_
  obtain ⟨one,used,more⟩ := Option.bind_eq_some.mp done_
  obtain ⟨tail,rest,output⟩ := Option.bind_eq_some.mp more
  exact ⟨one,tail,used,rest,(Option.some.inj output).symm⟩

private theorem consume_more (done_ : m.consume size p n header text service i s h k = some out) (le : k ≤ j) :
    m.consume size p n header text service i s h j = some out := by
  induction k generalizing s h i j out with
  | zero => exact finished done_
  | succ k ih =>
    cases stop : finish h s with
    | some v => cases done_.symm.trans (finished stop); exact finished stop
    | none =>
      obtain ⟨one,tail,send,rest,rfl⟩ := previous stop done_
      cases j
      · contradiction
      · exact continues stop send (ih rest (Nat.le_of_succ_le_succ le))

theorem more (done_ : m.execute size p sym header text ms args service h k = some out) (le : k ≤ j) :
    m.execute size p sym header text ms args service h j = some out := by
  obtain ⟨s,init,work⟩ := Option.bind_eq_some.mp done_
  rw [execute,init]
  exact consume_more work le

private theorem end_chain (stop : finish h s = some out) :
    IssuedAt size header text service i h out.journal out.heap out.effects ∧ out.journal.length ≤ k := by
  cases s <;> cases stop
  exact ⟨.nil,Nat.zero_le k⟩

private theorem raw (one : m.step size p n header text service i s h = some rec_) :
    run header text h (service i rec_.event.request) rec_.event.request size =
      some ⟨rec_.event.reply,rec_.heap,rec_.effects⟩ := by
  cases s <;> try contradiction
  obtain ⟨_,_,next⟩ := Option.bind_eq_some.mp one
  obtain ⟨v,hit,tail⟩ := Option.bind_eq_some.mp next
  obtain ⟨_,_,post⟩ := Option.bind_eq_some.mp tail
  obtain ⟨_,_,done_⟩ := Option.bind_eq_some.mp post
  cases done_
  exact hit

private theorem consume_chain (done_ : m.consume size p n header text service i s h k = some out) :
    IssuedAt size header text service i h out.journal out.heap out.effects ∧ out.journal.length ≤ k := by
  induction k generalizing s h i out with
  | zero => exact end_chain done_
  | succ n ih =>
    cases stop : finish h s with
    | some v => cases done_.symm.trans (finished stop); exact end_chain stop
    | none =>
      obtain ⟨one,tail,send,rest,rfl⟩ := previous stop done_
      obtain ⟨xs,bound⟩ := ih rest
      exact ⟨.more (raw send) xs,Nat.succ_le_succ bound⟩

theorem issued (done_ : m.execute size p sym header text ms args service h k = some out) :
    IssuedAt size header text service 0 h out.journal out.heap out.effects ∧ out.journal.length ≤ k := by
  obtain ⟨_,_,work⟩ := Option.bind_eq_some.mp done_
  exact consume_chain work

theorem unique (one : m.execute size p sym header text ms args service h k = some out)
    (two : m.execute size p sym header text ms args service h j = some ans) : out = ans :=
  Option.some.inj ((more one (Nat.le_max_left k j)).symm.trans (more two (Nat.le_max_right k j)))

theorem exact_budget (done_ : ∀ k, out.journal.length ≤ k → m.execute size p sym header text ms args service h k = some out) :
    m.execute size p sym header text ms args service h n = if out.journal.length ≤ n then some out else none := by
  split
  · apply done_; assumption
  · rename_i small
    cases ran : m.execute size p sym header text ms args service h n
    · rfl
    · have eq := unique ran (done_ _ (Nat.le_refl _))
      rw [eq] at ran
      exact (small (issued ran).2).elim

end Engine

end Vive.C.Sync.Lock
