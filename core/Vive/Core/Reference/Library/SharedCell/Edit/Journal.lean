-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.SharedCell.Edit.Editor
import Vive.Core.Reference.Library.SharedCell.Replay

/-! A complete verified edit has a precise journal of raw lock
    and unlock calls around a pure invocation of the selected
    editor. Its resulting bank is a single replacement at that key. -/
namespace Vive.Core.Reference.Library.SharedCell.Edit

open Provider (Oracle Execution recording)
open Dialogue (Exchange emitted)
open Provider.Shared (Bank install)
open Machine (Stop frame exec)
variable {id : UInt64} {oracle : Oracle σ} {bank : σ → Bank} {b : Linked p q}

inductive Journal (b : Linked p q) (oracle : Oracle σ) (bank : σ → Bank) (policy : RunPolicy)
    (id : UInt64) (ctx : Value) (m : Memory) (h : σ) : Stop → Memory → σ → List Exchange → Prop where
  | commit (before : bank h id = .ready b.lock.binding.element (full old))
      (lock : (Operation.lock true).attempt oracle id old m h waited (answer (.lock true) id old lm) mid)
      (acquired : bank mid = install (bank h) id (.held b.lock.binding.element))
      (update : exec p policy fuel (frame b.editor.proc #[some ctx,some old]) [] lm = .ok (.returned ok edits,um))
      (context : edits[0]! = some ctx') (payload : edits[1]! = some value)
      (unlock : Operation.unlock.attempt oracle id value um mid retried (answer .unlock id value mem) k)
      (after : bank k = install (bank h) id (.ready b.lock.binding.element (full value))) :
      Journal b oracle bank policy id ctx m h (.returned ok #[some (handle id),some ctx']) mem k
        (exchanges (.lock true) id old waited ++ exchanges .unlock id value retried)

private theorem replace (bank : Bank) : install (install bank id a) id b' = install bank id b' := by
  funext key
  by_cases same : id = key <;> simp [install,same]

variable (v : Verified source b) (lock : Supply b.lock.binding oracle bank id (.word 0))
  (unlock : ∀ value, Supply b.unlock.binding oracle bank id value)
  (start : Resident (bank h) id) (typed : Input b (bank h) id ctx)
include v lock unlock start typed

theorem Verified.recorded :
    Returned p q (recording oracle emitted) policy id ctx m (h,[]) stop mem (k,events) ↔
      Journal b oracle bank policy id ctx m h stop mem k events := by
  let get := fun s : σ × List Exchange => bank s.1
  have law : Laws b (recording oracle emitted) get id policy ctx (h,[]) :=
    v.laws lock.logging (fun item => (unlock item).logging) typed
  rw [Linked.behavior law (show Resident (get (h,[])) id from start)]
  constructor
  · intro cycle
    cases cycle with
    | completed take _ before held_ edit context value give _ _ stored =>
      obtain ⟨eq,fuel,update⟩ := v.editor_iff.mp edit
      cases eq
      obtain ⟨n,t,log⟩ := Binding.lockLog lock before take
      obtain ⟨j,u,last⟩ := Binding.unlockLog (unlock _) give
      rw [held_,replace] at stored
      rw [last,log,List.nil_append]
      exact .commit before t held_ update context value u stored
  · intro cycle
    cases cycle with
    | commit before take held_ inspect context payload give stored =>
      obtain ⟨_,locked,received,_,_⟩ := Binding.acquire (policy := policy) (xs := []) lock start take
      obtain ⟨_,released,returned,prior,complete⟩ := Binding.release (policy := policy)
        (xs := exchanges (.lock true) id _ _) (unlock _) give
      rw [b.same] at prior complete
      refine .completed locked received before held_ ?_ context payload released returned prior complete
      exact v.editor_iff.mpr ⟨rfl,_,inspect⟩

/-- Forgetting the log preserves exactly the executions.
    The bank changes at the edited key even if the editor refuses. -/
theorem Verified.returns : Returned p q oracle policy id ctx m h stop mem k ↔
    ∃ events, Journal b oracle bank policy id ctx m h stop mem k events := by
  simp only [←v.recorded lock unlock start typed]
  constructor
  · rintro ⟨raw,ran,vis⟩
    obtain ⟨xs,rec⟩ := ran.withLog emitted []
    exact ⟨xs,raw,rec,vis⟩
  · rintro ⟨_,raw,ran,vis⟩
    exact ⟨raw,ran.forgetLog,vis⟩

end Vive.Core.Reference.Library.SharedCell.Edit
