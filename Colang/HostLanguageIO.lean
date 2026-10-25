import Colang.HostLanguageWorker

/-!
A suspended system call keeps its descriptor and transfer cursor. A resuming
Language instruction consumes a fresh batch of replies. It extends the one
original transfer in the host log, including when further replies run out.
-/
namespace Colang.HostLanguage
open Host (Action Attempt Command Disposition Primitive Reply Resource Transfer)

/-- The snapshot after the descriptor and buffer have been checked and a
    prefix of replies has been observed. The raw machine keeps those owners. -/
def ioSnapshot (base : Data) (limit total : Nat) (rs : List Reply) : Data :=
  let tr := Host.transferFrom limit total 0 rs
  {base with
    reason := tr.outcome
    log := base.log ++ [.io total tr.attempts]
    pendingIO := if tr.outcome = .waiting then
      some ⟨limit, total, tr.cursor, tr.attempts, base.log⟩ else none}

/-- Independent replay of the entire descriptor history after any prefix. -/
theorem io_snapshot_logged (origin : Host.Machine) (base : Data) (limit total : Nat) (rs : List Reply)
    (prior : Host.exec origin base.log = some base.machine) :
    Host.exec origin (ioSnapshot base limit total rs).log = some base.machine := by
  have safe := (Host.transfer_safe limit total rs (pos := 0) (by omega)).1
  simp [ioSnapshot, Host.exec_append, prior, Host.exec, Host.perform, safe]

/-- The abstract transfer starts after the ordinary primitive has validated
    its descriptor and buffer; those uses remain in the original log. -/
def ioBase (x : Data) (op : Primitive) : Data := {x with log := x.log ++ op.uses.map Action.use}

theorem ordinary_snapshot (closed : Resource → Bool) (x : Data) (op : Primitive) (c : Host.Choice)
    (usable : Host.usable op.uses x.machine.live = true)
    (wait : (Host.expand (.call op) x.machine.live c).outcome = .waiting) :
    effect closed (.ordinary (.call op)) x () (reply c).env =
      some (.next false (ioSnapshot (ioBase x op) c.requestLimit c.transferSize c.replies) ()) := by
  obtain ⟨other, same, _, pending, actions⟩ := Host.expand_io_waiting wait
  cases same
  have uses := Host.uses_exec x.machine op.uses usable
  have safe := (Host.transfer_safe c.requestLimit c.transferSize c.replies (pos := 0) (by omega)).1
  have raw : Host.exec x.machine (Host.expand (.call op) x.machine.live c).actions = some x.machine := by
    simp [actions, Host.exec_append, uses, Host.exec, Host.perform, safe]
  rw [actions] at raw
  simp [effect, reply, emit, raw, wait, suspended, ioSnapshot, ioBase, pending, actions, List.append_assoc]

/-- Run the actual compiled call and its exit dispatch into the suspension
    proved by io_resume. No assumption on an invented saved cursor is needed. -/
theorem io_suspend {image : Image} {i next : Nat} {live : List Resource}
    {closed : Resource → Bool} (op : Primitive) (proc : image[i]? = some (code (cmdProc live (.call op) next)))
    (x : Data) (c : Host.Choice) (usable : Host.usable op.uses x.machine.live = true)
    (wait : (Host.expand (.call op) x.machine.live c).outcome = .waiting) :
    Language.run (runtime closed) image (.active i 0 x) () [reply c, admin] =
      some (.active i 3 (ioSnapshot (ioBase x op) c.requestLimit c.transferSize c.replies), ()) := by
  have issued := ordinary_snapshot closed x op c usable wait
  have reason :
      (ioSnapshot (ioBase x op) c.requestLimit c.transferSize c.replies).reason = .waiting :=
    (Host.expand_io_waiting wait).choose_spec.2.2.1
  have enter : Language.step (runtime closed) image (reply c) (.active i 0 x) () =
      some (.active i 2 (ioSnapshot (ioBase x op) c.requestLimit c.transferSize c.replies), ()) := by
    simp [Language.step, Language.fetch, Language.dispatch, proc, cmdProc, code, runtime, issued, Language.pick]
  simp only [Language.run, enter, Option.bind_some]
  simp [Language.step, Language.fetch, Language.dispatch, proc, cmdProc, code, runtime,
    Language.pick, admin, event, effect, reason]

private theorem resume_snapshot (base : Data) (limit total : Nat) (first later : List Reply)
    (pending : (Host.transferFrom limit total 0 first).outcome = .waiting) (fresh : later ≠ []) :
    let out := ioSnapshot base limit total (first ++ later)
    resumeIO (ioSnapshot base limit total first) later =
      some (.next (decide (out.reason = .next)) out ()) := by
  have ok := Host.transfer_safe limit total first (pos := 0) (by omega)
  have resumed := (Host.transfer_safe limit total later ok.2.2.1).1
  have again := Host.transfer_resume limit total 0 first later pending
  simp [resumeIO, ioSnapshot, fresh, pending, again, resumed]

/-- No replies are available. PC 3 retains both the original cursor and its
    descriptor without issuing another operation. -/
theorem io_idle {image : Image} {i next : Nat} {op : Primitive} {live : List Resource}
    {closed : Resource → Bool} (proc : image[i]? = some (code (cmdProc live (.call op) next))) (x : Data) :
    Language.step (runtime closed) image (ioTurn []) (.active i 3 x) () = some (.active i 3 x, ()) := by
  simp [Language.step, Language.fetch, Language.dispatch, proc, cmdProc, code, runtime, effect, ioTurn, resumeIO]

/-- The next batch resumes at the saved cursor, keeping all prior attempts.
    PC 1 continues after a successful transfer; PC 2 decides whether a
    further suspension is needed or a failure should unwind. -/
theorem io_resume {image : Image} {i next : Nat} {op : Primitive} {live : List Resource}
    {closed : Resource → Bool} (proc : image[i]? = some (code (cmdProc live (.call op) next)))
    (base : Data) (limit total : Nat) (first later : List Reply)
    (pending : (Host.transferFrom limit total 0 first).outcome = .waiting) (fresh : later ≠ []) :
    let x := ioSnapshot base limit total first
    let y := ioSnapshot base limit total (first ++ later)
    Language.step (runtime closed) image (ioTurn later) (.active i 3 x) () =
      some (.active i (if y.reason = .next then 1 else 2) y, ()) := by
  have move := resume_snapshot base limit total first later pending fresh
  dsimp only at move ⊢
  simp [Language.step, Language.fetch, Language.dispatch, proc, cmdProc, code, runtime, effect, ioTurn,
    move, Language.pick]

private theorem finished_stays (limit total pos : Nat) (rs more : List Reply)
    (done : (Host.transferFrom limit total pos rs).outcome ≠ .waiting) :
    Host.transferFrom limit total pos (rs ++ more) = Host.transferFrom limit total pos rs := by
  induction rs generalizing pos with
  | nil => cases more <;> by_cases full : pos = total <;> simp_all [Host.transferFrom]
  | cons r rs ih =>
    by_cases full : pos = total
    · simp [Host.transferFrom, full]
    · cases r with
      | error | cancel => simp [Host.transferFrom, full]
      | interrupted =>
        simp only [Host.transferFrom, full, ↓reduceIte] at done
        simp [Host.transferFrom, full, ih pos done]
      | count n =>
        by_cases progress : 0 < n ∧ n ≤ min limit (total - pos)
        · simp only [Host.transferFrom, full, progress, ↓reduceIte] at done
          simp [Host.transferFrom, full, progress, ih (pos + n) done]
        · simp [Host.transferFrom, full, progress]

def transferPC : Disposition → Nat
  | .waiting => 3
  | .next => 1
  | .failed | .cancelled => 2

/-- Schedule available batches until this transfer completes. An empty batch
    is an idle turn. On another short prefix, PC 2 dispatches back to PC 3. -/
def ioTurns (limit total : Nat) (first : List Reply) : List (List Reply) → List (Language.Turn Event)
  | [] => []
  | [] :: rest => ioTurn [] :: ioTurns limit total first rest
  | (r :: rs) :: rest =>
    let all := first ++ (r :: rs)
    if (Host.transferFrom limit total 0 all).outcome = .waiting then
      ioTurn (r :: rs) :: admin :: ioTurns limit total all rest
    else [ioTurn (r :: rs)]

/-- Arrival in arbitrarily many batches has exactly the cursor, raw attempt
    log, and outcome of supplying all replies together. The descriptor machine
    is unchanged throughout the transfer. -/
theorem io_resume_batches {image : Image} {i next : Nat} {op : Primitive} {live : List Resource}
    {closed : Resource → Bool} (proc : image[i]? = some (code (cmdProc live (.call op) next)))
    (base : Data) (limit total : Nat) (first : List Reply) (chunks : List (List Reply))
    (pending : (Host.transferFrom limit total 0 first).outcome = .waiting) :
    let y := ioSnapshot base limit total (first ++ chunks.flatten)
    Language.run (runtime closed) image (.active i 3 (ioSnapshot base limit total first)) ()
      (ioTurns limit total first chunks) = some (.active i (transferPC y.reason) y, ()) := by
  induction chunks generalizing first with
  | nil => simp [ioTurns, ioSnapshot, HostLanguage.transferPC, pending, Language.run]
  | cons chunk rest ih =>
    cases chunk with
    | nil =>
      simpa only [List.flatten_cons, List.nil_append, ioTurns, Language.run, io_idle proc, Option.bind_some]
        using ih first pending
    | cons r rs =>
      let all := first ++ (r :: rs)
      let out := Host.transferFrom limit total 0 all
      let y := ioSnapshot base limit total all
      have moved := io_resume (closed := closed) proc base limit total first (r :: rs) pending (by simp)
      have move : Language.step (runtime closed) image (ioTurn (r :: rs))
          (.active i 3 (ioSnapshot base limit total first)) () =
          some (.active i (if out.outcome = .next then 1 else 2) y, ()) := moved
      by_cases again : out.outcome = .waiting
      · have back : Language.step (runtime closed) image admin (.active i 2 y) () = some (.active i 3 y, ()) := by
          have why : y.reason = .waiting := again
          simp [Language.step, Language.fetch, Language.dispatch, proc, cmdProc, code, runtime, effect,
            Language.pick, admin, event, why]
        have need : (Host.transferFrom limit total 0 (first ++ r :: rs)).outcome = .waiting := again
        simpa [ioTurns, need, Language.run, move, again, back, List.append_assoc, all] using ih all again
      · have done : (Host.transferFrom limit total 0 (first ++ r :: rs)).outcome ≠ .waiting := again
        have identical : ioSnapshot base limit total (first ++ ((r :: rs) :: rest).flatten) = y := by
          simp only [List.flatten_cons, ← List.append_assoc, ioSnapshot, finished_stays limit total 0 all rest.flatten again, y, all]
        rw [identical]
        have pc : (if out.outcome = .next then 1 else 2) = transferPC y.reason := by
          rw [show y.reason = out.outcome from rfl]
          cases kind : out.outcome <;> first | rfl | exact False.elim (again kind)
        simp [ioTurns, done, Language.run, move, pc]

/-- A paused command can be resumed using the fields already recorded by the
    whole-host execution. Only the original grouped I/O event is extended. -/
theorem io_resume_witness {image : Image} {i next : Nat} {op : Primitive} {live : List Resource}
    {closed : Resource → Bool} (proc : image[i]? = some (code (cmdProc live (.call op) next)))
    (x y : Data) (c : Host.Choice) (chunks : List (List Reply))
    (source : (Host.expand (.call op) x.machine.live c).outcome = .waiting)
    (reason : y.reason = .waiting) (saved : y.pendingIO = some (suspended (.call op) x c))
    (log : y.log = x.log ++ (Host.expand (.call op) x.machine.live c).actions)
    (raw : Host.exec x.machine (Host.expand (.call op) x.machine.live c).actions = some y.machine) :
    let all := c.replies ++ chunks.flatten
    let base := {y with log := (ioBase x op).log}
    let out := ioSnapshot base c.requestLimit c.transferSize all
    let uses := op.uses.map Action.use
    Language.run (runtime closed) image (.active i 3 y) () (ioTurns c.requestLimit c.transferSize c.replies chunks) =
        some (.active i (transferPC out.reason) out, ()) ∧
      Host.exec x.machine (uses ++ [.io c.transferSize (Host.transferFrom c.requestLimit c.transferSize 0 all).attempts]) =
        some y.machine := by
  obtain ⟨other, same, _, pending, actions⟩ := Host.expand_io_waiting source
  cases same
  let base := {y with log := (ioBase x op).log}
  have checkpoint : y = ioSnapshot base c.requestLimit c.transferSize c.replies := by
    cases y
    simp_all [ioSnapshot, base, ioBase, suspended, List.append_assoc]
  have replay := io_resume_batches (closed := closed) proc base c.requestLimit c.transferSize c.replies chunks pending
  refine ⟨?_, ?_⟩
  · conv => lhs; arg 3; rw [checkpoint]
    exact replay
  · rw [actions, Host.exec_append] at raw
    cases checked : Host.exec x.machine (op.uses.map Action.use) with
    | none => simp [checked] at raw
    | some m =>
      have accepted rs := (Host.transfer_safe c.requestLimit c.transferSize rs (pos := 0) (by omega)).1
      simpa [Host.exec_append, checked, Host.exec, Host.perform, accepted] using raw

/-- From issuance through repeated suspension, the compiled call keeps the
    descriptor and storage owners acquired by the enclosing host. -/
theorem io_run {image : Image} {i next : Nat} {op : Primitive} {live : List Resource}
    {closed : Resource → Bool} (proc : image[i]? = some (code (cmdProc live (.call op) next)))
    (x : Data) (c : Host.Choice) (chunks : List (List Reply)) (usable : Host.usable op.uses x.machine.live = true)
    (source : (Host.expand (.call op) x.machine.live c).outcome = .waiting) :
    let out := ioSnapshot (ioBase x op) c.requestLimit c.transferSize (c.replies ++ chunks.flatten)
    Language.run (runtime closed) image (.active i 0 x) ()
      ([reply c, admin] ++ ioTurns c.requestLimit c.transferSize c.replies chunks) =
      some (.active i (transferPC out.reason) out, ()) := by
  have enter := io_suspend (closed := closed) op proc x c usable source
  have pending := (Host.expand_io_waiting source).choose_spec.2.2.1
  simpa only [chain, enter, Option.bind_some] using
    io_resume_batches (closed := closed) proc (ioBase x op) c.requestLimit c.transferSize c.replies chunks pending

end Colang.HostLanguage

namespace Colang.HostLanguage.OutputExample
open Host (Action Choice Resource)

private def outputEntry := Host.batch.idxOf (.acquire .outputFd) + 1
private def inherited : List Resource := [.encoded, .team, .slots, .jobs, .image]
private def ok : Choice := {group := {children := 1}}

/-- Execute every preceding command from main, including a successful start,
    foreground dispatch, and join in the compiled worker procedure. -/
private def beforeOutput : List (Language.Turn Event) :=
  (Host.batch.take (outputEntry - 1)).flatMap fun
    | .workers => [reply ok] ++ replayTurns ok.group ++ [reply ok, admin]
    | _ => [reply ok, admin]

private def runOutput (turns : List (Language.Turn Event)) :=
  Language.run (runtime (fun _ => true)) (Language.erase (compile Host.batch))
    (.active 1 0 {}) () (beforeOutput ++ turns)

private def shortWrite :=
  [reply ok, admin, reply {ok with transferSize := 5, replies := [.count 2]}, admin, admin]

-- The idle turn keeps the saved byte position and the output descriptor.
example : (runOutput shortWrite).bind (fun (q, _) => match q with
    | .active i pc x => some (i, pc, x.pendingIO.map IOState.cursor, x.machine.live)
    | _ => none) = some (outputEntry+1, 3, some 2, .outputFd :: inherited) := by decide +kernel

private def closeAndReport := [admin, reply ok, admin, reply ok, admin] ++ List.replicate 9 admin
private def finish := [ioTurn [.interrupted], admin, ioTurn [.count 3]] ++ closeAndReport

-- The same interrupted retry can arrive together with the successful count.
example : (runOutput (shortWrite ++ [ioTurn [.interrupted, .count 3]])).bind (fun (q, _) => match q with
    | .active _ pc x => some (pc, x.log.flatMap fun | .io _ attempts => attempts.map Host.Attempt.offset | _ => [])
    | _ => none) = some (1, [0, 2, 2]) := by decide +kernel

-- Resume through a second interruption, release outputFd, report, and return
-- through batch cleanup. The log records the byte address of every syscall.
set_option synthInstance.maxSize 2048 in
theorem batch_partial_resume_example : (runOutput (shortWrite ++ finish)).bind (fun (q, _) => do
    let (verdict, x) ← q.result?
    let groups := x.log.filterMap fun
      | .io _ (a :: rest) => some ((a :: rest).map Host.Attempt.offset)
      | _ => none
    let workers := x.log.filterMap fun | .worker e => some e | _ => none
    let replayed := Host.exec {} x.log == some x.machine
    return (verdict, workers, groups, x.machine.acquired.count .outputFd, x.machine.released.count .outputFd,
      x.machine.live, replayed)) =
    some (true, [.start 1, .work 0 .success, .join 1], [[0, 2, 2]], 1, 1, [], true) := by decide +kernel

-- A raw write that restarts at zero after the short count faults on replay.
example : Host.perform {} (.io 5 [⟨0, 5, .count 2⟩, ⟨0, 3, .interrupted⟩,
    ⟨2, 3, .count 3⟩]) = none := by decide +kernel

end Colang.HostLanguage.OutputExample
