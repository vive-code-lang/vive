-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Commands

/-!
# Ticket issuance and the immutable pointer

The first accepted publication sends the sole condition signal.
Only the publication counter changes on later successful attempts.
An unlocked reader writes the observation slot once.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

def Coherent (p : Runtime.Publication) := p.count ≤ 7 ∧ (p.count = 0 ↔ p.first = none)

namespace Mark
variable {e : Mark}

theorem granted (got : e.acquired = some n) : e.cmd = .acquire ∧ e.before.first = some n := by
  unfold acquired at got
  split at got <;> simp_all

theorem next_valid (ok : Coherent e.before) : Coherent e.next := by
  unfold next
  cases e.cmd <;> try exact ok
  case publish n =>
    dsimp only
    split
    · unfold Coherent
      dsimp only
      by_cases first : e.before.count = 0
      · simp [first]
      · have has : e.before.first ≠ none := mt ok.2.mpr first
        simp [first,has]
        omega
    · assumption

theorem kept (ok : Coherent e.before) (has : e.before.first = some n) :
    e.next.first = some n := by
  have old : e.before.count ≠ 0 := fun h => by rw [ok.2.mp h] at has; cases has
  cases kind : e.cmd <;> simp [next,kind,old,has]
  split <;> simp_all

theorem signals (ok : Coherent e.before) :
    e.next.first.toList = e.wake.toList ++ e.before.first.toList := by
  cases kind : e.cmd <;> simp [next,wake,kind]
  by_cases first : e.before.count = 0
  · simp [first,ok.2.mp first]
  · simp only [if_neg first,Option.toList_none,List.nil_append]
    split <;> rfl

theorem stores (fresh : e.cmd = .read → e.before.observed = none) :
    e.next.observed.toList = e.observed.toList ++ e.before.observed.toList := by
  cases kind : e.cmd <;> simp [next,observed,kind]
  case read => simp [fresh kind]
  case publish => split <;> rfl

end Mark

end Vive.C.Service.Body.Scheduling.Publishing
