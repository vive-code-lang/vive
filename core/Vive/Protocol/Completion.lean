-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Protocol.Settlement

/-! The complete request grammar after removing cancellation polls.
    There may be any number of rejected deliveries, each reconciled
    before the next attempt. A delivered transaction settles once. -/
namespace Vive.Interface.Settlement

def Request.operation : Request → Bool
  | .poll _ => false
  | _ => true

def operations (xs : List Request) := xs.filter Request.operation

theorem Session.operations (s : Session) (xs : List Request) :
    s.follow (Settlement.operations xs) = s.follow xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons cmd rest ih =>
    cases cmd <;> simp [Settlement.operations, Request.operation,Session.follow,List.foldlM] at *
    all_goals simp only [ih]

/-- Every complete trace, ignoring cancellation polls. -/
inductive Settles : List Request → Outcome → Prop
  | abandoned : Settles [.abandon,.finish .unapplied] .unapplied
  | acknowledged : Settles [.submit true true,.finish .applied] .applied
  | reconciled : Settles [.submit true false,.reconcile,.finish .applied] .applied
  | retry (rest : Settles xs r) : Settles (.submit false ack :: .reconcile :: xs) r

private def Remaining : Session → List Request → Outcome → Prop
  | .fresh, xs, r => Settles xs r
  | .uncertain false, xs, r => ∃ ys, xs = .reconcile :: ys ∧ Settles ys r
  | .uncertain true, xs, r => xs = [.reconcile,.finish .applied] ∧ r = .applied
  | .committed, xs, r => xs = [.finish .applied] ∧ r = .applied
  | .abandoned, xs, r => xs = [.finish .unapplied] ∧ r = .unapplied
  | .settled f, xs, r => xs = [] ∧ r = f

private theorem Remaining.before {start : Session}
    (edge : start.next? req = some next)
    (h : Remaining next (operations xs) result) :
    Remaining start (operations (req::xs)) result := by
  cases req with
  | poll _ => rw [Session.poll] at edge; cases edge; exact h
  | submit delivered ack =>
    cases start <;> try contradiction
    cases delivered
    · cases ack <;> cases edge <;> obtain ⟨ys,eq,rest⟩ := h
      all_goals change Settles (_ :: operations xs) _
      all_goals rw [eq]; exact .retry rest
    · cases ack <;> cases edge <;> obtain ⟨eq,rfl⟩ := h
      all_goals change Settles (_ :: operations xs) _
      all_goals rw [eq]; first | exact .reconciled | exact .acknowledged
  | reconcile =>
    cases start <;> try contradiction
    rename_i delivered
    cases delivered <;> cases edge
    · exact ⟨operations xs,rfl,h⟩
    · exact ⟨congrArg (Request.reconcile :: ·) h.1,h.2⟩
  | abandon =>
    cases start <;> cases edge
    obtain ⟨eq,rfl⟩ := h
    change Settles (.abandon :: operations xs) _
    rw [eq]
    exact .abandoned
  | finish f =>
    cases start <;> cases f <;> cases edge
    all_goals exact ⟨congrArg (_ :: ·) h.1,h.2⟩

private theorem remaining {s : Session} (finished : s.follow xs = some (.settled result)) :
    Remaining s (operations xs) result := by
  induction xs generalizing s with
  | nil => cases finished; exact ⟨rfl,rfl⟩
  | cons head tail ih =>
    obtain ⟨_,step,rest⟩ := Option.bind_eq_some.mp finished
    exact (ih rest).before step

theorem Settles.follow (history : Settles xs result) :
    Session.fresh.follow xs = some (.settled result) := by
  induction history with
  | abandoned | acknowledged | reconciled => rfl
  | retry _ ih => exact ih

theorem settles_iff : Settles (operations xs) result ↔ Session.fresh.follow xs = some (.settled result) :=
  ⟨fun h => (Session.operations .fresh xs).symm.trans h.follow, remaining⟩

private theorem submitted {s f : Session}
    (h : s.follow (xs ++ .submit delivered ack :: ys) = some f) :
    (if delivered && ack then Session.committed else .uncertain delivered).follow ys = some f := by
  rw [Session.follow,List.foldlM_append] at h
  obtain ⟨before,_,sent⟩ := Option.bind_eq_some.mp h
  cases before <;> try contradiction
  exact sent

/-- Between an unacknowledged request and reconciliation, the service
    can only poll cancellation. This holds also on an unfinished path. -/
theorem after_uncertain (h : Session.fresh.follow (xs ++ .submit delivered ack :: ys) = some f)
    (lost : (delivered && ack) = false) :
    operations ys = [] ∨ ∃ rest, operations ys = .reconcile :: rest := by
  have next := submitted h
  simp only [lost,Bool.false_eq_true,↓reduceIte] at next
  rw [← Session.operations] at next
  cases view : operations ys with
  | nil => exact .inl rfl
  | cons cmd rest =>
    have op : cmd.operation := (List.mem_filter.mp (show cmd ∈ operations ys by simp [view])).2
    rw [view] at next
    rcases uncertain (flags := []) next with rfl | ⟨c,rfl⟩
    · exact .inr ⟨_,rfl⟩
    · contradiction

/-- A delivered submit with a lost acknowledgment has one possible
    completed suffix. Polls of cancellation may occur throughout it. -/
theorem after_lost_ack (h : Session.fresh.follow (xs ++ .submit true false :: ys) = some (.settled r)) :
    operations ys = [.reconcile,.finish .applied] ∧ r = .applied :=
  remaining (submitted h)

end Vive.Interface.Settlement
