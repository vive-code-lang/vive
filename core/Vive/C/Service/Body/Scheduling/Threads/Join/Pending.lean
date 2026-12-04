-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Join.Account
import Vive.C.Service.Body.Scheduling.Threads.Steps

/-!
# Preserving a join request while the child executes

An outstanding join retains the exact lease. Its caller has
finished, so further selected turns can run the child, its
descendants, or peers. Other threads cannot consume this wait.
-/
namespace Vive.C.Service.Body.Scheduling.Threads.Join

theorem retained (valid : Retained x y) (req : CanCall x h) : CanCall y h := by
  obtain ⟨key,parallel,done_⟩ := req
  cases x <;> cases y <;> try contradiction
  obtain ⟨lease,caller,_⟩ := valid
  have same := caller.2 done_
  exact ⟨by simpa only [Option.map,lease] using key,parallel,by simpa only [Option.bind,same] using done_⟩

theorem continuing (began : Entered key side e z) (req : CanCall (some e) h) : CanCall z h := by
  obtain ⟨_,queued,rfl,_⟩ := began
  cases side
  · have returned := req.done
    change e.caller = .queued at queued
    simp [queued,Stage.result] at returned
  · exact ⟨req.owner,req.started,req.done⟩

theorem Slot.holds (ok : s.proper x) (valid : Action.valid a x y) : (Slot.finish s a).proper y := by
  intro h wait
  cases a with
  | internal => exact retained valid (ok _ wait)
  | create | decline =>
    rw [valid.1] at ok
    cases (ok _ wait).owner
  | enter key side =>
    cases x
    · contradiction
    · exact continuing valid (ok _ wait)
  | retire key left right =>
    by_cases yes : key.parallel
    · simp [Slot.finish,yes] at wait
    · simp only [Slot.finish,yes,Bool.false_eq_true,if_false] at wait
      rw [valid.1] at ok
      have req := ok h wait
      cases Option.some.inj req.owner
      exact (yes req.started).elim
  | halt => simp [Slot.finish] at wait
  | invalid => contradiction

theorem Proper.more (ok : Proper book s) (can : CanCall (atPath s path) key) : Proper (request book path key) s := by
  intro p h wait
  by_cases here : p = path
  · subst p
    simp [request,Slot.invoke] at wait
    cases wait
    exact can
  · simp [request,here] at wait
    exact ok p h wait

theorem Proper.next (ok : Proper book s) (take_ : Follows defs s e t) : Proper (Join.next book e) t :=
  fun p => Slot.holds (ok p) (take_.leases p)

theorem Proper.empty (ok : Proper book s) (done_ : s.1.stopped) (p : Path) : (book p).waiting = none := by
  cases hit : (book p).waiting
  · rfl
  · have bad := (ok p _ hit).owner
    rw [ended done_] at bad
    cases bad

end Vive.C.Service.Body.Scheduling.Threads.Join
