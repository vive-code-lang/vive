-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Routing
import Vive.Core.Reference.WorkerExecution

namespace Vive.Core.Native.ObjectC.Group
open Reference
variable {f g : Member p u} {inv : C.Objects.Group.Invocation} {xs : List Nat} {needed : List Nat} {y n : Nat}
variable (e : Edge f g needed inv xs y n) {s : Slots} {a : Argument} {j : Nat}

theorem Edge.direct (pos : e.plan[j]? = some a) : a.window = none := (e.input.place _ _ pos).2

theorem Edge.opened : ∃ parents, prepareCall s xs [] = .ok (some (Transfers.enter s e.plan,parents)) := by
  apply (e.input.enter (by simp) (by simp)).mp
  intro a mem w yes
  obtain ⟨_,at_⟩ := List.mem_iff_getElem?.mp mem
  rw [e.direct at_] at yes
  cases yes

theorem Edge.read (pos : e.plan[j]? = some a) : (Transfers.enter s e.plan)[j]? = some s[a.slot]! := by
  simp [Transfers.enter,pos,Transfers.read,e.direct pos]

theorem Edge.size : e.plan.length = g.worker.worker.params.length :=
  e.input.size.trans (e.arity.trans g.layout.2.1)

theorem Edge.fit (pos : e.plan[j]? = some a) : fits f g needed j a :=
  e.kinds (a,j) (List.mem_zipIdx_iff_getElem?.mpr pos)

theorem Edge.retains (hist : Reference.History p policy g.proc (entrySlots g.proc (Transfers.enter s e.plan)) pc out) :
    Transfers.Holds (Transfers.demands xs e.plan) (Transfers.enter s e.plan) out := by
  apply e.retention.returned g.found _ (Provider.History.lift hist)
  intro k hk
  have take : (g.key.1,k) ∈ e.retention.claims := e.retention.seed (List.mem_map_of_mem hk)
  obtain ⟨⟨a,j⟩,place,val⟩ := List.mem_filterMap.mp hk
  change (if Transfers.Needs xs a j then some j else none) = some k at val
  have eq : j = k := by split at val <;> first | exact Option.some.inj val | contradiction
  subst j
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp place)).1
  exact ⟨by simpa [Transfers.enter] using inside,take⟩

end Vive.Core.Native.ObjectC.Group
