-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Visit

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open Vive.Core.BitDemand (Observation)
variable {net : Network g} {r : Round g fs}

structure Recorded (net : Network g) (r : Round g fs) (n : String) (observation : Observation) : Prop where
  arguments : Covers observation.arguments (r.inputs.get! n)
  replies : ∀ msg ∈ observation.calls, Grants r.outputs msg
  plan : net.wide.contains n → r.plans.plans[n]? = some observation.plan

theorem recorded (net : Network g) (r : Round g fs) (n : String) (tail : List String) :
    Recorded net (visit net r n tail) n (report net r n) := by
  refine ⟨enough net r.inputs n (report net r n).arguments,?_,?_⟩
  · intro msg mem
    exact (exchange net r n).grants _ (Array.mem_toList.mpr mem)
  · intro key
    simp [visit_plan,key]

theorem Recorded.retained (held : Recorded net r k reply) (diff : n ≠ k) : Recorded net (visit net r n tail) k reply := by
  refine ⟨held.arguments.more (more net r.inputs n (report net r n).arguments k),?_,?_⟩
  · exact fun _ mem => (held.replies _ mem).more (exchange net r n).grows
  · simpa [visit_plan,diff] using held.plan

/-- A worker with an outstanding policy change remains queued.
An unqueued active worker has already published its exact current
report, including its plan, argument and two exit masks. -/
structure Ready (net : Network g) (s : Round g fs) : Prop where
  funded : Funded net s
  indexed : Indexed s.queue
  active : ∀ n ∈ s.queue.items, n ∈ net.active
  done : ∀ n ∈ net.active, n ∉ s.queue.items → Recorded net s n (report net s n)

theorem Ready.start (net : Network g) (fs : Vive.Core.BitDemand.Formals) : Ready net (begin net fs) := by
  have first := (begin_queue net fs).1
  refine ⟨.initial net fs,first ▸ .initial net.active,?_,?_⟩
  · rw [first]
    exact fun _ mem => Std.HashSet.mem_toList.mp mem
  · intro n mem no
    rw [first] at no
    exact (no (Std.HashSet.mem_toList.mpr mem)).elim

theorem Ready.visit (ready : Ready net r) (coh : Connected net) (head : r.queue.items = n :: tail) :
    Ready net (visit net r n tail) := by
  have here := ready.active n (head ▸ .head _)
  have slots := queued (net := net) ready.indexed head
  refine ⟨ready.funded.visit here,(ready.indexed.pop head).schedule _,?_,?_⟩
  · intro k m
    rcases (slots _).mp m with old|fresh
    · exact ready.active k (head ▸ .tail _ old)
    · exact clients coh ready.funded here fresh
  · intro k seen absent
    rw [slots] at absent
    have no : k ∉ (update net r n).2 := fun h => absent (.inr h)
    rw [←settled coh here seen no]
    by_cases current : n = k
    · subst k; exact recorded net r n tail
    · have prev : k ∉ r.queue.items := by
        rw [head,List.mem_cons]
        exact fun h => h.elim (Ne.symm current) (fun m => absent (.inl m))
      exact (ready.done k seen prev).retained current

structure Stable (net : Network g) (s : Round g fs) : Prop where
  funded : Funded net s
  empty : s.queue.items = []
  done : ∀ n ∈ net.active, Recorded net s n (report net s n)

theorem Ready.stable (ready : Ready net r) (empty : r.queue.items = []) : Stable net r :=
  ⟨ready.funded,empty,fun n m => ready.done n m (by simp [empty])⟩

end ViveProofs.Optimization.BitDemand.Calls
