-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Selection

/-!
# The actual pthread start and invocation in the parent frame

A handle exists for a successful, non-direct creation. Its right
trampoline uses exactly the captured bank and slot arguments,
while the caller evaluates its arm at entry. A conditional refusal
branches to its unstarted label with the parent frame intact.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

theorem spawned {site : Fork} (hit : spawn t owner_ site w b = .create h) (thread : h.parallel) :
    b = true ∧ site.mode ≠ .direct ∧ ∃ cap, capture (t.activate w) site.right.call = some cap ∧
      h = rent w ⟨t,site,some cap,owner_⟩ := by
  unfold spawn at hit
  cases captured : capture (t.activate w) site.right.call
  · simp [captured] at hit
  · cases mode : site.mode <;> cases b <;> simp [captured,mode] at hit <;>
      subst h <;> first | contradiction | simp

theorem selected {s : State} {p : Path} (picked : (choose s p b).action = .create lease) :
    ∃ t f, invoking (s.1.locate p) = some t ∧ statement (s.1.locate p) = some (.inr (.fork f)) ∧
      spawn t (owner s.1 p) f s.2 b = .create lease := by
  unfold choose at picked
  dsimp only at picked
  split at picked
  · contradiction
  · split at picked <;> contradiction
  · split at picked
    · exact ⟨_,_,by assumption,by assumption,picked⟩
    · contradiction

def Created (s : State) (p : Path) (lease : Lease) :=
  let h := lease.saved
  invoking (s.1.locate p) = some h.parent ∧ statement (s.1.locate p) = some (.inr (.fork h.site)) ∧
    h.site.mode ≠ .direct ∧ ∃ cap, capture (h.parent.activate s.2) h.site.right.call = some cap ∧
      h.capture = some cap ∧ h.owner = owner s.1 p ∧ rent s.2 h = lease

theorem issued (hit : (choose s p b).action = .create lease) (thread : lease.parallel) :
    b = true ∧ Created s p lease := by
  obtain ⟨parent,fork,actor,code,step⟩ := selected hit
  obtain ⟨ok,mode,cap,at_,rfl⟩ := spawned step thread
  exact ⟨ok,actor,code,mode,cap,at_,rfl,rfl,rfl⟩

theorem Follows.declined {site : Fork} {label : String} (h : Follows defs s e t) (refusal : e.action = .decline parent site label) :
    t.1.locate e.path = some (.active {parent with frame := {parent.frame with next := label}} .effect) ∧ t.2 = s.2 := by
  have got := h.response
  simp only [Threads.response,refusal] at got
  exact of_decide_eq_true got

theorem Follows.entered (h : Follows defs s e t) (begin_ : e.action = .enter lease side) :
    ∃ a, actualEntry defs s e.path side = some a ∧
      t.1.locate (e.path ++ [side]) = some (.active a.toThread .effect) ∧ t.2 = a.world := by
  have got := h.response
  simp only [Threads.response,begin_] at got
  cases seen : actualEntry defs s e.path side
  · simp [seen] at got
  · simp only [seen,Option.any] at got
    exact ⟨_,rfl,of_decide_eq_true got⟩


end Vive.C.Service.Body.Scheduling.Threads
