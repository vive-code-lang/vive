-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Choices

/-!
# Waiting is independent of a later creation result

A turn that chooses an already blocked request can wait again.
A pthread creation decision is examined only at a fork, where
either outcome changes the task. Thus the set of productive
lanes at a valid state is independent of the choice of startup
result.
-/
namespace Vive.C.Service.Body.Scheduling

private theorem queued {s : Scope} :
    (initialChild defs started s w side peer).run cfg ≠ some .still := by
  unfold initialChild
  cases s.enter defs w side peer with
  | none => simp [Effect.run]
  | some pair =>
    obtain ⟨scope,child⟩ := pair
    dsimp only
    cases scope.granularity
    · rw [Effect.run_map]
      intro wait_
      obtain ⟨turn,_,bad⟩ := Option.map_eq_some'.mp wait_
      cases bad
    · simp [Effect.run]

private theorem placed (e : Effect (Option Turn)) :
    (e.map (Option.map (Turn.place f))).run cfg = some .still ↔ e.run cfg = some .still := by
  rw [Effect.run_map]
  cases e.run cfg with
  | none => rfl
  | some turn => cases turn <;> simp [Turn.place]

theorem visit_wait (task : Task) (h : (visit defs i before w task).run cfg = some .still) :
    (visit defs i after w task).run cfg = some .still := by
  induction task generalizing i with
  | active => exact active_wait h
  | part => exact label_wait h
  | blocked | queued | done | exit => exact h
  | joined s l r left right =>
    simp only [visit] at h ⊢
    cases done_ : s.finish l r with
    | some _ => simp [done_,Effect.run] at h
    | none =>
      cases choose : s.pickLeft l r i <;> simp only [done_,choose,Bool.false_eq_true,if_pos,if_neg] at *
      · by_cases wait_ : r.pending
        · exact (queued (by simpa [wait_] using h)).elim
        · simp only [wait_,Bool.false_eq_true,if_false,placed] at h ⊢
          exact right h
      · by_cases wait_ : l.pending
        · exact (queued (by simpa [wait_] using h)).elim
        · simp only [wait_,Bool.false_eq_true,if_false,placed] at h ⊢
          exact left h

theorem Valid.enabled {how : Starts} (ok : Valid defs cfg how s)
    (go : attempt defs cfg how s lane = some (.move u))
    (hit : (how.select i).1 % s.1.width = (how.select lane).1 % s.1.width) :
    ∃ t, attempt defs cfg how s i = some (.move t) := by
  obtain ⟨turn,ran⟩ := ok i
  cases turn with
  | move t => exact ⟨t,ran⟩
  | still =>
    change (visit defs (how.select i).1 (how.select i).2 s.2 s.1).run cfg = some .still at ran
    have idle := visit_wait (after := (how.select lane).2) s.1 ran
    rw [same s.1.depth s.1 (Nat.le_refl _) hit] at idle
    change attempt defs cfg how s lane = some .still at idle
    rw [go] at idle
    cases idle

end Vive.C.Service.Body.Scheduling
