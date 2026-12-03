-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Inputs
import Vive.Core.Reference.BankLifetime.Session

namespace Vive.Core.Reference.BankLifetime
namespace Linked

open Scheduler (Activation Task World boot)
open Table (Flow)
open Interleaving.Schedule (run)

variable {rule : Classifier} {p : Checked} {args : Slots} {t u : Task}

/-- Ownership supplied directly by the caller starts at generation zero
    in the scheduler's empty argument bank. Track its origin separately
    from generations minted by an allocation instruction. -/
structure Tracked (p : Checked) (args : Slots) (task : Task) (world : World) (rule : Classifier := defaultRule) : Prop where
  plan : Covered p rule
  control : Admitted p args.size task rule
  space : args.size ≤ 2^63
  lineage : Flow (suppliedBanks args) (2^63) (positions task) world.nextBank

theorem Tracked.named (live : Tracked p args t w rule) : (positions t).NamedBelow w.nextBank :=
  live.lineage.named (supplied_names live.space)

theorem Tracked.then (live : Tracked p args t w rule) (ok : Admitted p args.size u rule) (part : Transition t w u z) :
    Tracked p args u z rule := ⟨live.plan,ok,live.space,live.lineage.trans part⟩

theorem Tracked.schedule (live : Tracked p args t w) (ran : run p cfg policy t w ticks = .ok (u,z)) :
    Tracked p args u z ∧ Transition t w u z := by
  obtain ⟨ok,part⟩ := live.control.schedule live.plan ran
  exact ⟨live.then ok part,part⟩

theorem Covered.host (plan : Covered p rule) (found : p.findProc? name = some q)
    (arity : args.size = q.decl.args.length) (space : args.size ≤ 2^63) :
    Tracked p args (boot q args grants mem 17).1 (boot q args grants mem 17).2 rule :=
  ⟨plan,plan.start found arity,space,supplied_start⟩

/-- The boundary where a supplied owner's default epoch can coincide
    with the first issued generation of its original argument bank. -/
def ImportedZero (args : Slots) (first last : Table) (key : References.View) (token : Nat) (xs : Array UInt64) :=
  key.epoch = 0 ∧ (∃ initial, args[key.bank]! = some (.owner token initial) ∧ initial.size ≤ xs.size) ∧
    ¬first.Stamped key ∧ last.Stamped key

def Continuous (mid : Table) (key : References.View) (realm token other : Nat) (xs ys : Array UInt64) :=
  ∃ ms, mid.Holds key realm token ms ∧ other = token ∧ xs.size ≤ ms.size ∧ ms.size ≤ ys.size

theorem Tracked.interval (live : Tracked p args t w rule)
    (first : (positions t).Holds key realm token xs)
    (pre : Transition t w mid v) (post : Transition mid v u z)
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys ∨ ImportedZero args (positions t) (positions u) key token xs := by
  by_cases stamped : (positions t).Stamped key
  · exact .inl (Flow.continuous live.named pre post first last (.inl stamped))
  by_cases issued : (positions u).Stamped key
  · obtain ⟨age,prior⟩ := imported live.lineage first stamped
    exact .inr ⟨age,prior,stamped,issued⟩
  · exact .inl (Flow.continuous live.named pre post first last (.inr issued))

/-- For open inputs, loss of continuity between two observations is
    possible only at the imported-to-issued boundary of generation zero. -/
theorem Tracked.through (live : Tracked p args t w)
    (first : (positions t).Holds key realm token xs)
    (before : run p cfg policy t w steps = .ok (mid,v)) (after : run p cfg' policy' mid v more = .ok (u,z))
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys ∨ ImportedZero args (positions t) (positions u) key token xs := by
  obtain ⟨here,part⟩ := live.schedule before
  exact live.interval first part (here.schedule after).2 last

theorem Tracked.closed (live : Tracked p args t w) (input : Ready args) : Session p args.size t w := by
  apply Session.mk live.plan live.control
  apply live.lineage.valid
  refine ⟨supplied_names live.space,?_⟩
  rintro c ⟨i,old⟩ id xs held
  have supplied := (Table.frame_get.mp old).2.2
  exact (input.vacant (supplied.trans held)).elim

end Linked

end Vive.Core.Reference.BankLifetime
