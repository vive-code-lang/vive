-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Select
import Vive.Core.Reference.BankLifetime.Lifetime
import Vive.Core.Reference.Interleaving.Authority.Execution

namespace Vive.Core.Reference.BankLifetime
namespace Linked
open Scheduler (Activation Task World)
open Interleaving.Hosted (focus)
open Interleaving.Schedule (run)
open Scheduler (boot)
open References (View)

/-- Entry-grounded control and issuance facts at a successful scheduler prefix. -/
structure Session (p : Checked) (need : Nat) (t : Task) (w : World) : Prop where
  plan : Covered p
  control : Admitted p need t
  inventory : (positions t).Valid w.nextBank

variable {a : Activation} {p : Checked} {t u : Task} {key : View}

theorem Admitted.step (live : Admitted p need t) (plan : Covered p) (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    Admitted p need u ∧ Transition t w u z := by
  have accepts : Handles p World.nextBank (Scheduler.active p cfg policy) := fun ready ran => ready.advance plan ran
  exact live.visit accepts ran

theorem Admitted.schedule (live : Admitted p need t) (plan : Covered p) (ran : run p cfg policy t w ticks = .ok (u,z)) :
    Admitted p need u ∧ Transition t w u z := by
  induction ticks generalizing t w with
  | nil => cases ran; exact ⟨live,.same _ _⟩
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,selected,rest⟩ := Result.bind_ok ran
    obtain ⟨next,part⟩ := live.step plan selected
    obtain ⟨last,tail⟩ := ih next rest
    exact ⟨last,part.trans tail⟩

theorem Session.step (live : Session p need t w) (ran : Scheduler.step p cfg policy tick w t = .ok (u,z)) :
    Session p need u z ∧ Transition t w u z := by
  obtain ⟨valid,path⟩ := live.control.step live.plan ran
  exact ⟨⟨live.plan,valid,path.valid live.inventory⟩,path⟩

theorem Session.schedule (live : Session p need t w) (ran : run p cfg policy t w ticks = .ok (u,z)) :
    Session p need u z ∧ Transition t w u z := by
  obtain ⟨valid,path⟩ := live.control.schedule live.plan ran
  exact ⟨⟨live.plan,valid,path.valid live.inventory⟩,path⟩

theorem Covered.initial (plan : Covered p) (found : p.findProc? name = some q)
    (arity : args.size = q.decl.args.length) (space : args.size ≤ 2^63) (input : Ready args) :
    Session p args.size (boot q args grants mem 17).1 (boot q args grants mem 17).2 :=
  ⟨plan,plan.start found arity,started input space⟩

/-- Initialize the task exactly as the executable Reference runner.
    The entry may recursively call and join other admitted procedures. -/
theorem Covered.prefix (plan : Covered p) (found : p.findProc? name = some q)
    (arity : args.size = q.decl.args.length) (space : args.size ≤ 2^63) (input : Ready args)
    (ran : run p cfg policy (boot q args grants mem 17).1 (boot q args grants mem 17).2 ticks = .ok (t,w)) :
    Session p args.size t w := ((plan.initial found arity space input).schedule ran).1

theorem Session.identity (live : Session p need t w) (first : focus from_ t = some a)
    (old : Locates key realm a i token xs) (ran : run p cfg policy t w ticks = .ok (u,z))
    (last : focus to_ u = some b) (now : Locates key realm b j other ys) :
    other = token ∧ xs.size ≤ ys.size :=
  Table.Flow.identity live.inventory (live.schedule ran).2 (old.holds first) (now.holds last)

/-- Resolving a locator after an arbitrary interval implies it had backing
    at every intermediate cut, including while its caller was suspended. -/
theorem Session.through (live : Session p need t w) (first : (positions t).Holds key realm token xs)
    (before : run p cfg policy t w steps = .ok (mid,v))
    (after : run p cfg' policy' mid v more = .ok (u,z))
    (last : (positions u).Holds key realm other ys) :
    ∃ ms, (positions mid).Holds key realm token ms ∧ other = token ∧ xs.size ≤ ms.size ∧ ms.size ≤ ys.size := by
  obtain ⟨prefix_,part⟩ := live.schedule before
  exact Table.Flow.through live.inventory part (prefix_.schedule after).2 first last

theorem Session.retired (live : Session p need t w) (seen : focus path t = some a)
    (past : Past key a i) (gone : a.frame.slots[i]! = none)
    (ran : run p cfg policy t w ticks = .ok (u,z)) : ¬(positions u).Holds key realm token xs := by
  obtain ⟨r,at_,name,age⟩ := past
  have here := occurs seen at_
  rw [gone] at here
  exact Table.Flow.retired live.inventory.toNamedBelow (live.schedule ran).2 here name age

/-- A concrete drop appends the allocation's receipt. In every subsequent
    schedule its locator fails in every active, parked and returned frame. -/
theorem Session.drop (live : Session p need (.active a) w) (loc : Locates key realm a i token xs)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.drop i) y n)) :
    ∃ b z, Scheduler.active p cfg policy a w = .ok (.active b,z) ∧
      z.memory.released = w.memory.released.push token ∧
      ∀ cfg' policy' ticks task world, run p cfg' policy' (.active b) z ticks = .ok (task,world) →
        ∀ id cells, ¬(positions task).Holds key realm id cells := by
  obtain ⟨b,z,did,_,closed⟩ := loc.drop (w := w) (cfg := cfg) (policy := policy) (p := p) site
  have seen : focus [] (.active a) = some a := rfl
  have valid := (live.step (tick := 0) did).1
  refine ⟨b,z,did,closed.receipt,?_⟩
  intro _ _ _ _ _ ran _ _
  exact valid.retired (path := []) rfl (closed.cursor (loc.past seen live.inventory)) closed.vacant ran

end Linked

end Vive.Core.Reference.BankLifetime
