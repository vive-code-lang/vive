import Vive.Core.Optimize.Compaction.Close
import Vive.Core.ReferenceHistory

namespace Vive.Core.CursorClose
open Reference

/-- An exhausted read preserves its cursor and every owned element. -/
theorem after_refused_next
    (raw : runOp policy slots mem (.compactNext cursor dst) = .ok result)
    (refused : result.ok = false) :
    ∃ cap c, liveAt result.slots cursor = .ok (.compact cap c) ∧ c.unread = [] := by
  obtain ⟨⟨cap,c⟩,read,tail⟩ := Result.bind_ok raw
  change (do
    let .compact cap state ← liveAt slots cursor | throw "reference: expected compaction cursor"
    pure (cap,state)) = .ok (cap,c) at read
  obtain ⟨value,live,shape⟩ := Result.bind_ok read
  cases value <;> simp [pure,Except.pure,throw,Except.error] at shape
  case compact cap' c' =>
    obtain ⟨rfl,rfl⟩ := shape
    cases c' using Compaction.casesUnread with
    | mk kept holes unread =>
      cases unread with
      | nil =>
        simp [Compaction.next,pure,Except.pure] at tail
        cases tail
        exact ⟨cap',Compaction.mk kept holes ([] : List Value),live,rfl⟩
      | cons head rest =>
        simp [Compaction.next,pure,Except.pure] at tail
        cases tail
        contradiction

/-- Closing an exhausted cursor only transfers its existing kept prefix and
    capacity; it neither copies elements nor changes allocator state. -/
theorem close_exact (observed : liveAt slots cursor = .ok (.compact cap c))
    (empty : c.unread = []) :
    runOp policy slots mem (.compactClose dst cursor) =
      .ok ⟨true,(slots.set! cursor none).set! dst (some (.buffer cap c.kept)),mem⟩ := by
  change (show Result Effect from do
    let (capacity,state) ← (do
      let .compact cap state ← liveAt slots cursor | throw "reference: expected compaction cursor"
      pure (cap,state))
    let some cells := state.close | return ⟨false,slots,mem⟩
    return ⟨true,(slots.set! cursor none).set! dst (some (.buffer capacity cells)),mem⟩) = _
  simp [observed,empty,Compaction.close,Compaction.finish,Compaction.contents,
    pure,Except.pure,bind,Except.bind]

theorem close_result (observed : liveAt slots cursor = .ok (.compact cap c))
    (empty : c.unread = [])
    (raw : runOp policy slots mem (.compactClose dst cursor) = .ok result) :
    result.ok = true ∧ result.slots = (slots.set! cursor none).set! dst (some (.buffer cap c.kept)) ∧
      result.mem = mem := by
  have exactResult := close_exact (dst := dst) (policy := policy) (mem := mem) observed empty
  rw [raw] at exactResult
  cases exactResult
  exact ⟨rfl,rfl,rfl⟩

theorem Certificate.edge (cert : Certificate proc pc cursor) {pred : Nat} {instr : Instr}
    (atPC : proc.code[pred]? = some instr) : incoming pc cursor pred instr = true := by
  apply List.all_eq_true.mp cert.edges (instr,pred)
  apply List.mem_zipIdx_iff_getElem?.mpr
  simpa using atPC

private theorem step_kind (hit : incoming pc cursor pred (.step op yes no) = true)
    (arrived : (if ok then yes else no) = pc) :
    (∃ dst, op = .compactNext cursor dst ∧ ok = false) ∨
    (∃ dst, pred = pc ∧ op = .compactClose dst cursor ∧ ok = false) := by
  cases op <;> try (simp only [incoming,decide_eq_true_eq] at hit; cases ok <;> simp_all)

private theorem history_exhausted (history : History p policy proc start pc slots) :
    ∀ {cursor}, Certificate proc pc cursor →
      ∃ cap c, liveAt slots cursor = .ok (.compact cap c) ∧ c.unread = [] := by
  induction history with
  | entry =>
    intro cursor cert
    exact False.elim (cert.nonentry rfl)
  | jump prior atPC ih =>
    intro cursor cert
    have bad := cert.edge atPC
    simp only [incoming,decide_eq_true_eq] at bad
    exact False.elim (bad rfl)
  | op prior atPC raw ih =>
    intro cursor cert
    rcases step_kind (cert.edge atPC) rfl with next | stutter
    · obtain ⟨dst,rfl,refused⟩ := next
      exact after_refused_next raw refused
    · obtain ⟨dst,same,rfl,refused⟩ := stutter
      obtain ⟨cap,c,observed,empty⟩ := ih (same ▸ cert)
      have succeeded := (close_result observed empty raw).1
      exact False.elim (by simp_all)
  | windowRefused prior atPC refused ih =>
    intro cursor cert
    rcases step_kind (ok := false) (cert.edge atPC) rfl with next | stutter <;> simp_all
  | call prior atPC prepared found body exitAt ih bodyIH =>
    intro cursor cert
    rcases step_kind (cert.edge atPC) rfl with next | stutter <;> simp_all

theorem Certificate.exhausted (cert : Certificate proc pc cursor)
    (history : History p policy proc start pc slots) :
    ∃ cap c, liveAt slots cursor = .ok (.compact cap c) ∧ c.unread = [] :=
  history_exhausted history cert

/-- Exact close result on an actual history, including unchanged allocator
    state and transfer of the identical capacity and kept element array. -/
theorem Certificate.on_history (cert : Certificate proc pc cursor)
    (history : History p policy proc start pc slots) :
    ∃ cap c, liveAt slots cursor = .ok (.compact cap c) ∧ c.unread = [] ∧
      runOp policy slots mem (.compactClose dst cursor) =
        .ok ⟨true,(slots.set! cursor none).set! dst (some (.buffer cap c.kept)),mem⟩ := by
  obtain ⟨cap,c,observed,empty⟩ := cert.exhausted history
  exact ⟨cap,c,observed,empty,close_exact observed empty⟩

theorem Certificate.on_prefix (cert : Certificate proc pc cursor)
    (reach : Reachable p policy root args initial proc pc slots) :
    ∃ cap c, liveAt slots cursor = .ok (.compact cap c) ∧ c.unread = [] ∧
      runOp policy slots mem (.compactClose dst cursor) =
        .ok ⟨true,(slots.set! cursor none).set! dst (some (.buffer cap c.kept)),mem⟩ := by
  obtain ⟨start,history⟩ := reach.history
  exact cert.on_history history

end Vive.Core.CursorClose
