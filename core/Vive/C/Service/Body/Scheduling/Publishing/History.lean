-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Publishing.Rules
import Vive.C.Service.Body.Scheduling.Publishing.Events

/-!
# The history of accesses to the publication pointer

The signal and report sequences are exactly the values retained
in the two runtime pointers. Every read has a prior grant and
there is at most one such read in a finite execution.
-/
namespace Vive.C.Service.Body.Scheduling.Publishing

structure Ledger (s : State) (es : List Mark) : Prop where
  valid : Coherent (snapshot s.2)
  released : es.filterMap Mark.wake = s.2.first.toList
  reported : es.filterMap Mark.observed = s.2.libraries.publication.toList
  ordered : Ordered es
  active : ∀ p ∈ readers s, ∃ n, s.2.first = some n ∧ Access p n es

namespace Ledger

theorem initial {s : State} (empty_ : snapshot s.2 = {}) (ok : Legal s) : Ledger s [] := by
  have cold : s.2.first = none := congrArg Runtime.Publication.first empty_
  have unused : s.2.libraries.publication = none := congrArg Runtime.Publication.observed empty_
  exact ⟨by rw [empty_];simp [Coherent],by simp [cold],by simp [unused],.empty,by simp [ok.2 cold]⟩

variable {s : State} (ledger : Ledger s es)
include ledger

theorem signaled (h : s.2.first = some n) : ∃ f ∈ es, f.wake = some n := by
  have mem : n ∈ es.filterMap Mark.wake := by simp [ledger.released,h]
  exact List.mem_filterMap.mp mem

theorem next (step_ : Follows s (mark s i) t) : Ledger t (mark s i :: es) := by
  let e := mark s i
  obtain ⟨updated,fresh,pending⟩ := step_
  change snapshot t.2 = e.next at updated
  have ready : Coherent e.before := ledger.valid
  have keep (v : Nat) (has : s.2.first = some v) : t.2.first = some v := by
    change (snapshot t.2).first = some v
    rw [updated]
    exact Mark.kept ready has
  constructor
  · rw [updated]
    exact Mark.next_valid ready
  · change (e::es).filterMap _ = (snapshot t.2).first.toList
    rw [records,ledger.released,updated,Mark.signals ready]
    rfl
  · change (e::es).filterMap _ = (snapshot t.2).observed.toList
    rw [records,ledger.reported,updated,Mark.stores fresh]
    rfl
  · exact .next (fun h => ledger.active _ (reader h)) ledger.ordered
  · intro p mem
    rcases pending p mem with ⟨known,different,_⟩|⟨grant,got⟩
    · obtain ⟨n,has,permit⟩ := ledger.active p known
      exact ⟨n,keep n has,.park different permit⟩
    · obtain ⟨n,issued⟩ := Option.isSome_iff_exists.mp got
      have has : s.2.first = some n := (Mark.granted issued).2
      exact ⟨n,keep n has,.grant grant issued (ledger.signaled has)⟩

omit ledger in
private theorem tally (ordered : Ordered ms) :
    (ms.filter fun e => e.cmd == .read).length = (ms.filterMap Mark.observed).length := by
  induction ordered with
  | empty => rfl
  | @next e _ can _ ih =>
    by_cases cmd : e.cmd = .read
    · obtain ⟨n,hit,_⟩ := can cmd
      simp [records,Mark.observed,cmd,hit,ih]
    · simp [records,Mark.observed,cmd,ih]

theorem unique : (es.filter fun e => e.cmd == .read).length ≤ 1 := by
  rw [tally ledger.ordered,ledger.reported]
  cases s.2.libraries.publication <;> simp

end Ledger

end Vive.C.Service.Body.Scheduling.Publishing
