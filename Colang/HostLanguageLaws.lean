import Colang.HostLanguageWorker

/-! The host's semantic instance of the common checker. A block carries its
    resource context, outstanding child IDs, and a lower bound on its worker phase.
    Its log must replay on the independent host machine from an empty process. -/
namespace Colang.HostLanguage

open HostWorker (Mode)

def Logged (x : Data) : Prop := Host.exec {} x.log = some x.machine

structure Group (mode : Mode) (live : List Host.Resource) (x : Data) : Prop where
  owners : x.machine.live = live
  backing : Host.usable Host.borrowed x.machine.live = true
  handles : x.machine.pending = x.worker.live
  progress : loopPC mode ≤ loopPC x.worker.mode
  noIO : x.pendingIO = none

/-- The cursor and its consumed prefix can replay against any later attempts. -/
structure Saved (live : List Host.Resource) (x : Data) (io : IOState) : Prop where
  owners : x.machine.live = live
  prefixRun : Host.exec {} io.priorLog = some x.machine
  borrows : ∃ op prior, (op = Host.Primitive.readImage ∨ op = .writeOutput ∨ op = .report) ∧
    Host.usable op.uses live = true ∧ io.priorLog = prior ++ op.uses.map Host.Action.use
  history : x.log = io.priorLog ++ [.io io.total io.attempts]
  bound : io.cursor ≤ io.total
  resume : ∀ later, Host.replayIo io.total 0 (io.attempts ++ later) =
    Host.replayIo io.total io.cursor later

def HasIO (live : List Host.Resource) (x : Data) : Prop :=
  ∃ io, x.pendingIO = some io ∧ Saved live x io

def Local : Ty → Data → Prop
  | .ready live, x => x.machine.live = live ∧ x.machine.pending = [] ∧ x.reason ≠ .waiting ∧ x.pendingIO = none
  | .spawn live, x => Group .spawning live x
  | .work live, x => Group .working live x
  | .join live, x => Group .joining live x
  | .drained live, x => Group .done live x
  | .interrupted live, x => x.machine.pending = [] ∧ (x.reason = .waiting → HasIO live x) ∧
      (x.reason ≠ .waiting → x.pendingIO = none)
  | .paused live, x => x.machine.pending = [] ∧ x.reason = .waiting ∧ HasIO live x
  | .closing, x => x.machine.pending = [] ∧ x.reason ≠ .waiting ∧ x.pendingIO = none
  | .final, x => x.machine.live = [] ∧ x.machine.pending = [] ∧ x.reason ≠ .waiting ∧ x.pendingIO = none

structure Represents (t : Ty) (x : Data) : Prop where
  accounted : Host.Accounted x.machine
  log : Logged x
  localState : Local t x

def model : Language.Model Unit Ty Data Cut Unit where
  rep _ t x _ := Represents t x
  world _ := True
  family := Empty.elim
  acts _ _ _ := True
  tolerates _ _ _ := True

private theorem log_append {x : Data} {xs : List Host.Action} {m : Host.Machine}
    (prior : Logged x) (actual : Host.exec x.machine xs = some m) :
    Host.exec {} (x.log ++ xs) = some m := by
  change Host.exec {} x.log = some x.machine at prior
  simpa [Host.exec_append, prior] using actual

private def Next (a b : Ty) (f : Option (Language.Effect Data Unit)) : Prop :=
  match f with
  | some .wait => True
  | some (.next ok x _) => Represents (if ok then a else b) x
  | none => False

private theorem suspend_saved {cmd : Host.Command} {x : Data} {c : Host.Choice} {m : Host.Machine}
    (prior : Logged x) (checked : Host.checkFrom x.machine.live [cmd] = true)
    (ran : Host.exec x.machine (Host.expand cmd x.machine.live c).actions = some m)
    (wait : (Host.expand cmd x.machine.live c).outcome = .waiting) :
    let f := Host.expand cmd x.machine.live c
    let y := { x with
      machine := m
      log := x.log ++ f.actions
      reason := f.outcome
      pendingIO := some (suspended cmd x c) }
    HasIO (Host.liveAfter x.machine.live cmd) y := by
  obtain ⟨op, rfl, isIO, paused, actions⟩ := Host.expand_io_waiting wait
  have covered : Host.usable op.uses x.machine.live = true := by
    simpa [Host.checkFrom] using checked
  have uses := Host.uses_exec x.machine op.uses covered
  obtain ⟨raw, _, bound, _⟩ := Host.transfer_safe c.requestLimit c.transferSize c.replies (pos := 0) (Nat.zero_le _)
  have same : m = x.machine := by
    rw [actions, Host.exec_append, uses] at ran
    simpa [Host.exec, Host.perform, raw] using ran.symm
  subst m
  refine ⟨suspended (.call op) x c, rfl, rfl, log_append prior uses, ⟨op, x.log, isIO, covered, rfl⟩, ?_, bound, ?_⟩
  · simp [suspended, actions, List.append_assoc]
  · exact Host.replay_after_wait c.requestLimit c.transferSize 0 c.replies paused

private theorem ordinary_next {live : List Host.Resource} {cmd : Host.Command} {x : Data}
    (here : Represents (.ready live) x) (checked : Host.checkFrom live [cmd] = true)
    (closed : Host.Resource → Bool) (e : Event) :
    Next (.ready (Host.liveAfter live cmd)) (.interrupted (Host.liveAfter live cmd))
      (effect closed (.ordinary cmd) x () e) := by
  obtain ⟨acc, logged, owners, joined, _⟩ := here
  cases response : e.command with
  | none => simp [effect, response, Next]
  | some c =>
    have chk : Host.checkFrom x.machine.live [cmd] = true := by simpa [owners] using checked
    obtain ⟨m, ran, live', idle, good, _⟩ := Host.expand_safe cmd c x.machine [] chk acc joined
    by_cases cont : (Host.expand cmd x.machine.live c).outcome = .next
    · simp [effect, response, emit, ran, cont, Next]
      exact ⟨good, log_append logged ran,
        live'.trans (by simpa [owners] using Host.expanded_live cmd x.machine.live c cont), idle, by simp, rfl⟩
    · by_cases pause : (Host.expand cmd x.machine.live c).outcome = .waiting
      · simp [effect, response, emit, ran, pause, Next]
        refine ⟨good, log_append logged ran, idle, (fun _ => ?_), fun no => (no rfl).elim⟩
        simpa [pause, ← owners] using suspend_saved logged chk ran pause
      · simp [effect, response, emit, ran, pause, cont, Next]
        exact ⟨good, log_append logged ran, idle, (fun bad => (pause bad).elim), fun _ => rfl⟩

private theorem waiting_next {live : List Host.Resource} {x : Data}
    (rep : Represents (.interrupted live) x) (closed : Host.Resource → Bool) (e : Event) :
    Next (.paused live) .closing (effect closed .isWaiting x () e) := by
  obtain ⟨acc, logged, idle, paused, cleared⟩ := rep
  by_cases h : x.reason = .waiting
  · simp [effect, Next, h]
    exact ⟨acc, logged, idle, h, paused h⟩
  · simp [effect, Next, h]
    exact ⟨acc, logged, idle, h, cleared h⟩

private theorem resume_next {live : List Host.Resource} {x : Data} (here : Represents (.paused live) x)
    (rs : List Host.Reply) : Next (.ready live) (.interrupted live) (resumeIO x rs) := by
  obtain ⟨acc, logged, idle, _, io, pending, saved⟩ := here
  cases rs with
  | nil => simp [resumeIO, Next]
  | cons r rs =>
    let tr := Host.transferFrom io.limit io.total io.cursor (r :: rs)
    let more := { io with cursor := tr.cursor, attempts := io.attempts ++ tr.attempts }
    let y := { x with
      reason := tr.outcome
      log := io.priorLog ++ [Host.Action.io io.total more.attempts]
      pendingIO := if tr.outcome = Host.Disposition.waiting then some more else none }
    obtain ⟨replayed, _, bound, _⟩ := Host.transfer_safe io.limit io.total (r :: rs) saved.bound
    have full : Host.replayIo io.total 0 more.attempts = some tr.cursor :=
      (saved.resume tr.attempts).trans replayed
    have history : Logged y := by
      simp [Logged, y, Host.exec_append, saved.prefixRun, Host.exec, Host.perform, full]
    have raw : resumeIO x (r :: rs) = some (.next (decide (tr.outcome = .next)) y ()) := by
      simp [resumeIO, pending, replayed, y, more, tr]
    rw [raw]
    by_cases cont : tr.outcome = .next
    · simp [Next, cont]
      exact ⟨acc, history, saved.owners, idle, by simp [y, cont], by simp [y, cont]⟩
    · simp [Next, cont]
      refine ⟨acc, history, idle, (fun wait => ?_), fun no => ?_⟩
      · change tr.outcome = .waiting at wait
        refine ⟨more, by simp [y, wait], saved.owners, saved.prefixRun, saved.borrows, rfl, bound, ?_⟩
        intro suffix
        change Host.replayIo io.total 0 ((io.attempts ++ tr.attempts) ++ suffix) = _
        rw [List.append_assoc, saved.resume]
        exact Host.replay_after_wait io.limit io.total io.cursor (r :: rs) wait suffix
      · change tr.outcome ≠ .waiting at no
        simp [y, no]

private theorem begin_next {live : List Host.Resource} {x : Data}
    (here : Represents (.ready live) x) (backing : Host.usable Host.borrowed live = true)
    (closed : Host.Resource → Bool) (e : Event) :
    Next (.spawn live) .closing (effect closed .groupBegin x () e) := by
  obtain ⟨acc, logged, owners, idle, _, noIO⟩ := here
  cases response : e.command with
  | none => simp [effect, response, Next]
  | some c =>
    cases stop : c.before with
    | true => exact (by simpa [effect, response, stop, Next, Local] using
        (show Represents .closing { x with reason := .cancelled } from ⟨acc, logged, idle, by simp, noIO⟩))
    | false =>
      cases timed : c.clockStarted with
      | false => simpa [effect, response, stop, timed, Next, Local] using
          (show Represents .closing { x with reason := .failed } from ⟨acc, logged, idle, by simp, noIO⟩)
      | true =>
        simp [effect, response, stop, timed, Next]
        refine ⟨acc, logged, owners, owners ▸ backing, by simpa using idle, ?_, noIO⟩
        change loopPC .spawning ≤ loopPC (HostWorker.initial c.group.children).mode
        cases (HostWorker.initial c.group.children).mode <;> decide

private def modeType (live : List Host.Resource) : Mode → Ty
  | .spawning => .spawn live
  | .working => .work live
  | .joining => .join live
  | .done => .drained live

private theorem local_mode (live : List Host.Resource) (mode : Mode) (x : Data) :
    Local (modeType live mode) x ↔ Group mode live x := by cases mode <;> rfl

private theorem worker_next (live : List Host.Resource) (mode later : Mode)
    (adjacent : loopPC later = loopPC mode + 1) {x : Data}
    (rep : Represents (modeType live mode) x) (turn : HostWorker.Turn) :
    Next (modeType live mode) (modeType live later) (stepWorker mode x turn) := by
  obtain ⟨acc, log, localF⟩ := rep
  have g := (local_mode live mode x).mp localF
  by_cases current : x.worker.mode = mode
  · cases tick : HostWorker.step x.worker turn with
    | mk next ev =>
      have raw : HostWorker.run x.machine.pending ev.toList = some next.live := by
        simpa [tick, g.handles] using HostWorker.step_ledger x.worker turn
      have actual := Host.worker_exec x.machine ev.toList next.live g.backing raw
      have onward := forward x.worker turn
      simp [tick, current] at onward
      by_cases stays : next.mode = mode
      · simp [stepWorker, current, tick, emit, actual, stays, Next]
        exact ⟨acc, log_append log actual, (local_mode ..).mpr
          ⟨g.owners, g.backing, rfl, by simp [stays], g.noIO⟩⟩
      · simp [stepWorker, current, tick, emit, actual, stays, Next]
        exact ⟨acc, log_append log actual, (local_mode ..).mpr
          ⟨g.owners, g.backing, rfl, adjacent ▸ strict onward stays, g.noIO⟩⟩
  · simp [stepWorker, current, Next]
    exact ⟨acc, log, (local_mode ..).mpr
      ⟨g.owners, g.backing, g.handles, adjacent ▸ strict g.progress current, g.noIO⟩⟩

private theorem groupEnd_next {live : List Host.Resource} {x : Data}
    (here : Represents (.drained live) x) (closed : Host.Resource → Bool) (e : Event) :
    Next (.ready live) .closing (effect closed .groupEnd x () e) := by
  obtain ⟨acc, logged, g⟩ := here
  change Group .done live x at g
  have done : x.worker.mode = .done := by
    have order := g.progress
    cases m : x.worker.mode <;> simp_all [loopPC]
  have idle := g.handles.trans (HostWorker.cleanup_ready x.worker done).2
  by_cases success : Host.disposition (x.worker.outcome.retain ((e.command.map Host.Choice.result).getD .success)) = .next
  · simp [effect, done, idle, Next, success]
    exact ⟨acc, logged, g.owners, idle, by simp, g.noIO⟩
  · simp [effect, done, idle, Next, success]
    exact ⟨acc, logged, idle, Host.disposition_ne_wait _, g.noIO⟩

private theorem cleanup_next {x : Data} (here : Represents .closing x) (closed : Host.Resource → Bool)
    (e : Event) : Next .closing .final (effect closed .releaseHead x () e) := by
  obtain ⟨acc, log, idle, finishedIO, noIO⟩ := here
  cases owners : x.machine.live with
  | nil => simpa [effect, finishedIO, owners, Next] using
      (show Represents .final x from ⟨acc, log, owners, idle, finishedIO, noIO⟩)
  | cons r rs =>
    let m := { x.machine with live := x.machine.live.erase r, released := r :: x.machine.released }
    have has : r ∈ x.machine.live := by simp [owners]
    have ran : Host.exec x.machine [.release r] = some m := by
      simp [Host.exec, Host.perform, has, idle, m]
    have good : Host.Accounted m := List.perm_middle.trans
      (((List.perm_cons_erase has).symm.append_right _).trans acc)
    simp [effect, finishedIO, owners, Next, emit, ran]
    refine ⟨good, log_append log ran, idle, ?_, noIO⟩
    change (if _ then Host.Disposition.failed else x.reason) ≠ .waiting
    split <;> simp_all

private def Answer (outs : Option Ty × Option Ty) (r : Option (Language.Effect Data Unit)) : Prop :=
  r = some .wait ∨ ∃ b y t, r = some (.next b y ()) ∧ Language.pick outs b = some t ∧ Represents t y

private theorem answered {a b : Ty} {r : Option (Language.Effect Data Unit)} (checked : Next a b r) :
    Answer (some a, some b) r := by
  cases r with
  | none => contradiction
  | some eff =>
    cases eff with
    | wait => exact .inl rfl
    | next v x g =>
      cases g
      cases v
      · exact .inr ⟨false, x, b, rfl, rfl, checked⟩
      · exact .inr ⟨true, x, a, rfl, rfl, checked⟩

private theorem primitive {op : Op} {t : Ty} {out : Option Ty × Option Ty} {x : Data}
    (checked : primRule op t = some out) (rep : Represents t x)
    (closed : Host.Resource → Bool) (e : Event) : Answer out (effect closed op x () e) := by
  cases op <;> cases t <;> simp only [primRule] at checked <;> try contradiction
  case ordinary.ready cmd live =>
    split at checked
    next valid =>
      cases checked
      exact answered (ordinary_next rep (Bool.and_eq_true_iff.mp valid).2 closed e)
    next => contradiction
  case isWaiting.interrupted live =>
    cases checked
    exact answered (waiting_next rep closed e)
  case resume.paused live =>
    cases checked
    exact answered (resume_next rep e.replies)
  case groupBegin.ready live =>
    split at checked
    next valid => cases checked; exact answered (begin_next rep valid closed e)
    next => contradiction
  case spawn.spawn live =>
    cases checked
    exact answered (worker_next live .spawning .working rfl rep e.worker)
  case work.work live =>
    cases checked
    exact answered (worker_next live .working .joining rfl rep e.worker)
  case join.join live =>
    cases checked
    exact answered (worker_next live .joining .done rfl rep e.worker)
  case groupEnd.drained live =>
    cases checked
    exact answered (groupEnd_next rep closed e)
  case releaseHead.closing =>
    cases checked
    exact answered (cleanup_next rep closed e)
  case verdict.final =>
    cases checked
    apply answered
    by_cases success : x.reason = .next <;> simpa [Next, effect, success] using rep

/-- These are semantic laws for the actual checked host primitives and the independent
    action machine. Native calls supply allocation results, child admissions and join
    receipts, syscall replies, and close results. The C/OS implementation of those
    observations and timely delivery of receipts remain outside this instance. -/
theorem laws (closed : Host.Resource → Bool) : Language.Laws rules (runtime closed) model where
  widen := by
    intro d s t x g fit rep
    change fits s t = true at fit
    change Represents s x at rep
    change Represents t x
    cases s <;> cases t <;> simp [fits] at fit <;> try (first | subst_vars; exact rep | contradiction)
    exact ⟨rep.accounted, rep.log, rep.localState.2⟩
  refl := by intros; trivial
  stable := by intros _ _ _ _ _ _ rep; exact rep
  descend := by intro cut; cases cut
  left := by intro cut; cases cut
  right := by intro cut; cases cut
  primitive := by
    intro op t outs d x g e rule rep _
    cases g
    rcases primitive rule rep closed e with wait | ⟨b, y, u, result, edge, here⟩
    · exact .inl wait
    · exact .inr ⟨b, y, (), u, result, edge, here, trivial, trivial⟩
  partition := by intro cut; cases cut
  recombine := by intro cut; cases cut

end Colang.HostLanguage
