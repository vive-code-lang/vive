-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Allocation
import ViveProofs.Optimization.BitDemand.Calls.Publication

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

variable {net : Network g} {r : Round g fs}

def incoming (net : Network g) (s : Round g fs) (n : String) := notify net s.inputs n (report net s n).arguments

def update (net : Network g) (s : Round g fs) (n : String) :=
  (report net s n).calls.foldl publish (s.outputs,(incoming net s n).2)

theorem exchange (net : Network g) (s : Round g fs) (n : String) :
    Published (s.outputs,(incoming net s n).2) (report net s n).calls.toList (update net s n) := by
  unfold update
  rw [←Array.foldl_toList]
  exact publishes _ _

theorem visit_inputs : (visit net r n tail).inputs = (incoming net r n).1 := rfl
theorem visit_outputs : (visit net r n tail).outputs = (update net r n).1 := rfl
theorem visit_queue : (visit net r n tail).queue = (update net r n).2.foldl Queue.push (pop r.queue n tail) := rfl
theorem visit_budget : (visit net r n tail).budget = r.budget - (proc net n).code.size := rfl
theorem visit_plan (k : String) : (visit net r n tail).plans.plans[k]? =
    if net.wide.contains n ∧ n = k then some (report net r n).plan else r.plans.plans[k]? := by
  simp only [visit]
  by_cases wide : net.wide.contains n <;> simp [wide,Vive.Core.BitDemand.Collected.insert,Std.HashMap.getElem?_insert]

theorem Funded.visit (f : Funded net r) (here : n ∈ net.active) : Funded net (visit net r n tail) := by
  have pub := exchange net r n
  refine ⟨f.input.notify here,fun k m => pub.present k (f.output k m),
    fun k m => (f.arguments k m).trans (more _ _ _ _ _),fun k m b => (f.returns k m b).trans (pub.grows k b),?_⟩
  intro k h
  rw [visit_plan]
  split
  · rename_i yes
    exact (h (yes.2 ▸ yes.1)).elim
  · exact f.plans k h

theorem queued (ok : Indexed r.queue) (head : r.queue.items = n :: tail) (k : String) :
    k ∈ (visit net r n tail).queue.items ↔ k ∈ tail ∨ k ∈ (update net r n).2 :=
  scheduled (ok.pop head) _ k

theorem clients (coh : Connected net) (f : Funded net r) (here : n ∈ net.active)
    (seen : k ∈ (update net r n).2) : k ∈ net.active := by
  rcases (exchange net r n).targets _ seen with incoming_|⟨m,mem,rfl⟩
  · exact wakes coh here incoming_
  · exact (f.input _).mp (destination (Array.mem_toList.mp mem))

/-- A worker omitted from the next queue sees precisely the same
entry policies of its direct callees and its own exit policies. -/
theorem settled (coh : Connected net) (here : n ∈ net.active) (client : k ∈ net.active)
    (stays : k ∉ (update net r n).2) : report net r k = report net (visit net r n tail) k := by
  have pub := exchange net r n
  apply response
  · exact unchanged coh here client (fun m => stays (pub.keeps m))
  · apply Classical.byContradiction
    exact fun ne => stays (pub.wake _ ne)

end ViveProofs.Optimization.BitDemand.Calls
