-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Threads.Steps

/-!
# Returning from a generated pthread join

At a retirement both immediate arms have returned; their entire
subtrees have already retired. The continuation restores the
exact parked stack and selects the label for these two status
codes, including either partial-success case.
-/
namespace Vive.C.Service.Body.Scheduling.Threads

theorem locate_append (t : Task) (p q : Path) :
    t.locate (p++q) = (t.locate p).bind (·.locate q) := by
  induction p generalizing t with
  | nil => simp [Task.locate]
  | cons side rest ih => cases t <;> simp [Task.locate,ih]

theorem complete_ (hit : status t = .complete v) : t = .done v.code v.local_ := by
  cases t <;> simp [status] at hit
  cases hit
  rfl

theorem retiring (at_ : atPath s p = some ⟨lease,.complete x,.complete y⟩) :
    ∃ scope, s.1.locate p = some (.joined scope (.done x.code x.local_) (.done y.code y.local_)) ∧
      holding s p scope = lease := by
  obtain ⟨scope,l,r,here,eq⟩ := site at_
  obtain ⟨frame,left,right⟩ := Entry.mk.inj eq
  rw [complete_ left.symm,complete_ right.symm] at here
  exact ⟨_,here,frame.symm⟩

theorem descendants (here : s.1.locate p = some (.joined scope (.done a ls) (.done b rs))) :
    atPath s (p ++ side::tail) = none := by
  unfold atPath
  rw [locate_append,here]
  cases side <;> cases tail <;> rfl

theorem Follows.retired (h : Follows defs s e t) (join : e.action = .retire lease l r) :
    (∃ scope, s.1.locate e.path = some (.joined scope (.done l.code l.local_) (.done r.code r.local_)) ∧
      holding s e.path scope = lease) ∧
    (∀ side tail, atPath s (e.path ++ side::tail) = none) ∧
    t.1.locate e.path = some (.active (lease.resume l r) .effect) ∧ t.2 = s.2 := by
  have rule := h.leases e.path
  simp only [Event.use,true_or,if_true,join,Action.valid] at rule
  have done_ := retiring rule.1
  obtain ⟨_,here,_⟩ := done_
  have result := h.response
  simp only [Threads.response,join] at result
  exact ⟨retiring rule.1,fun _ _ => descendants here,of_decide_eq_true result⟩

theorem Lease.restored (h : Lease) (l r : Result) :
    (h.resume l r).callers = h.saved.parent.callers ∧ (h.resume l r).frame =
      {h.saved.parent.frame with next := h.saved.site.next (l.code != 0) (r.code != 0)} := ⟨rfl,rfl⟩

end Vive.C.Service.Body.Scheduling.Threads
