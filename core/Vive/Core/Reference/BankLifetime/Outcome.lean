-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Session
import Vive.Core.Reference.Interleaving.Execute

namespace Vive.Core.Reference.BankLifetime
open Scheduler (World Task Outcome boot report)
open Interleaving.Schedule (run)
open Table (Flow)

def output (o : Outcome) : Table := positions (.returned o.stop o.held o.banks)

/-- The public result projects the release history into each returned
    row. It keeps the same owner, payload and generation cursor. -/
theorem reporting {w : World} :
    Flow (positions (.returned stop held banks)) w.nextBank (output (report stop held banks w)) w.nextBank := by
  cases stop
  · unfold output report positions
    apply Flow.frame
    apply Evolution.pointwise
    intro i t head
    simp only [Array.getElem?_map] at head
    obtain ⟨r,source,rfl⟩ := Option.map_eq_some.mp head
    exact ⟨r,source,(Grows.same _).since rfl rfl rfl⟩
  · exact .same _ _

namespace Linked
variable {p : Checked} {args : Slots} {q : CheckedProc}

/-- Relate any observed cut of the actual budgeted run to its reported
    rows, with their reconstructed receipts. -/
theorem Covered.finished (plan : Covered p) (found : p.findProc? name = some q)
    (arity : args.size = q.decl.args.length) (space : args.size ≤ 2^63) (input : Ready args)
    (cut : ticks <+: List.range fuel)
    (seen : run p cfg policy (boot q args grants mem 17).1 (boot q args grants mem 17).2 ticks = .ok (t,w))
    (done : Scheduler.execute p q args grants cfg policy fuel mem = .ok out) :
    ∃ next, Flow (positions t) w.nextBank (output out) next ∧ (output out).Valid next := by
  obtain ⟨stop,held,banks,z,finished,rfl⟩ := Interleaving.Schedule.executed_iff.mp done
  obtain ⟨tail,eq⟩ := cut
  rw [←eq,Interleaving.Schedule.run_append,seen] at finished
  have more : run p cfg policy t w tail = .ok (.returned stop held banks,z) := finished
  have pre := plan.prefix found arity space input seen
  have flow := (pre.schedule more).2.trans (reporting (w := z))
  exact ⟨_,flow,flow.valid pre.inventory⟩

theorem Covered.outputIdentity (plan : Covered p) (found : p.findProc? name = some q)
    (arity : args.size = q.decl.args.length) (space : args.size ≤ 2^63) (input : Ready args)
    (cut : ticks <+: List.range fuel)
    (seen : run p cfg policy (boot q args grants mem 17).1 (boot q args grants mem 17).2 ticks = .ok (t,w))
    (atCut : (positions t).Holds key realm token xs)
    (done : Scheduler.execute p q args grants cfg policy fuel mem = .ok out)
    (final_ : (output out).Holds key realm other ys) : other = token ∧ xs.size ≤ ys.size := by
  obtain ⟨_,flow,_⟩ := plan.finished found arity space input cut seen done
  exact Flow.identity (plan.prefix found arity space input seen).inventory flow atCut final_

end Linked

end Vive.Core.Reference.BankLifetime
