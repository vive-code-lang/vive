-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Watching.Merge

/-! Each production agenda operation delivers the subscription
    implied by its union-find event. Reading an unresolved
    registered class subscribes the current body. -/

namespace ViveProofs.Inference.Discovery.Watching

open Vive.Surface Vive.Surface.Elaboration
open Unification

open PrivateInputs (Watch Agenda Pending)

theorem subscribed (p : Pending old) (r : Var) : Signal p.queue (p.subscribe r).queue .unchanged := by
  unfold Pending.subscribe
  dsimp only
  split
  · exact .refl _
  · rename_i ds hit
    refine ⟨rfl,fun _ h => h,id,?_⟩
    intro _ i prev seen
    unfold Follows revise
    dsimp only [Pending.keep]
    rw [Std.HashMap.getElem?_insert]
    by_cases eq : r = i
    · subst i
      cases Option.some.inj (hit.symm.trans seen)
      refine ⟨ds.insert p.queue.current,by simp,?_⟩
      intro j old_
      exact Std.HashSet.mem_insert.mpr (.inr old_)
    · simp only [beq_iff_eq,eq,↓reduceIte,seen]
      exact ⟨prev,rfl,fun _ h => h⟩

theorem listens (p : Pending old) {r : Var} (seen : p.queue.watch[r]? = some ds) :
    ∃ readers, (p.subscribe r).queue.watch[r]? = some readers ∧ p.queue.current ∈ readers := by
  unfold Pending.subscribe
  dsimp only
  split
  · rename_i no; rw [no] at seen; cases seen
  rename_i more hit
  exact ⟨more.insert p.queue.current,by simp [Pending.keep],Std.HashSet.mem_insert_self⟩

private theorem away (p : Pending old) (k r : Var) (ne : k ≠ r) :
    (p.wake k).queue.watch[r]? = p.queue.watch[r]? := by
  unfold Pending.wake
  dsimp only
  split <;> simp [Std.HashMap.getElem?_erase,ne]

private theorem wake_current (p : Pending old) (k : Var) : (p.wake k).queue.current = p.queue.current := by
  unfold Pending.wake
  dsimp only
  split <;> rfl

theorem ready (p : Pending old) (k : Var) : Signal p.queue (p.wake k).queue (.typed k) := by
  have h := wake p k
  refine ⟨wake_current ..,h.retains,h.flags,?_⟩
  intro schedule r deps seen
  simp only [revise,Option.some.injEq]
  by_cases same : r = k
  · subst r
    rw [if_pos rfl]
    intro i hit
    apply h.ready schedule
    simpa [readers,Std.HashMap.getD_eq_getD_getElem?,seen] using hit
  · rw [if_neg same]
    exact Follows.same ((away p k r (Ne.symm same)).trans seen)

def response (p : Pending old) (e : Update) : Pending old :=
  match e with
  | .unchanged => p
  | .typed k => p.wake k
  | .joined r s => p.join r s

theorem dispatch (p : Pending old) (e : Update) : Signal p.queue (response p e).queue e := by
  cases e with
  | unchanged => exact .refl _
  | typed k => exact ready ..
  | joined r s => exact joined ..

end ViveProofs.Inference.Discovery.Watching
