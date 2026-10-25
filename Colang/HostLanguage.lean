import Colang.HostLanguageWorker
import Colang.HostLanguageIO

/-!
The machine below is Language.step on the erased command procedures. The host
semantics for comparison is Host.lower followed by its independent custody ledger.
-/
namespace Colang.HostLanguage
open Host (Action Command Resource Choice Disposition Fragment)
open Language (Instr)

private theorem prim_step {turn : Language.Turn Event} (found : image[i]? = some body) (instr : body[pc]? = some (.prim op yes no))
    (effectOK : effect closed op x () turn.env = some (.next side y ())) :
    Walk closed image (.active i pc x) (.active i (Language.pick (yes,no) side) y) := by
  apply Walk.single turn
  simp [Language.step, Language.fetch, Language.dispatch, runtime, found, instr, effectOK]

private theorem tail_step (found : image[i]? = some body) (instr : body[pc]? = some (.tail target)) :
    Walk closed image (.active i pc x) (.active target 0 x) := by
  apply Walk.single admin
  simp [Language.step, Language.fetch, Language.dispatch, found, instr]

private theorem ret_step (found : image[i]? = some body) (instr : body[pc]? = some (.ret b)) :
    Walk closed image (.active i pc x) (.returned b x) := by
  apply Walk.single admin
  simp [Language.step, Language.fetch, Language.dispatch, found, instr]

/-- Agreement records the entire action sequence and its effect on the raw
    owner ledger, including the outstanding owner set at suspended prefixes. -/
structure Match (x : Data) (f : Fragment) (y : Data) : Prop where
  log : y.log = x.log ++ f.actions
  raw : Host.exec x.machine f.actions = some y.machine
  live : y.machine.live = f.remaining

private theorem unwind_run (cleanup : image[0]? = some (code cleanupProc)) (closed : Resource → Bool)
    (x : Data) (live : List Resource) (owners : x.machine.live = live)
    (joined : x.machine.pending = []) (proceed : x.reason ≠ .waiting) :
    let f := Host.unwind live x.reason closed
    ∃ y, Walk closed image (.active 0 0 x) (.returned (decide (y.reason = .next)) y) ∧
      Match x f y ∧ y.reason = f.outcome := by
  induction live generalizing x with
  | nil =>
    have first : Walk closed image (.active 0 0 x) (.active 0 1 x) :=
      prim_step (pc := 0) (op := .releaseHead) (yes := 0) (no := 1) (closed := closed) (x := x) (side := false) cleanup (by rfl) (turn := admin) (by simp [effect, proceed, owners])
    have second : Walk closed image (.active 0 1 x)
        (.active 0 (Language.pick (2,3) (decide (x.reason = .next))) x) :=
      prim_step (pc := 1) (op := .verdict) (yes := 2) (no := 3) (closed := closed) (x := x) cleanup (by rfl) (turn := admin) rfl
    have third : Walk closed image (.active 0 (Language.pick (2,3) (decide (x.reason = .next))) x)
        (.returned (decide (x.reason = .next)) x) := by
      by_cases next : x.reason = .next
      · simpa [next, Language.pick] using ret_step (x := x) (closed := closed) cleanup (pc := 2) (b := true) (by rfl)
      · simpa [next, Language.pick] using ret_step (x := x) (closed := closed) cleanup (pc := 3) (b := false) (by rfl)
    exact ⟨x, (first.trans second).trans third, ⟨by simp [Host.unwind], rfl, owners⟩, by simp [Host.unwind]⟩
  | cons r rs ih =>
    let midM := { x.machine with live := rs, released := r :: x.machine.released }
    let why : Disposition := if x.reason = .next && !closed r then .failed else x.reason
    let mid : Data := { x with machine := midM, log := x.log ++ [.release r], reason := why }
    have run1 : Host.perform x.machine (.release r) = some midM := by
      simp [Host.perform, owners, joined, midM]
    have first : Walk closed image (.active 0 0 x) (.active 0 0 mid) :=
      prim_step (pc := 0) (op := .releaseHead) (yes := 0) (no := 1) (closed := closed) (side := true) (x := x) cleanup (by rfl) (turn := admin) (by simp [effect, proceed, owners, emit, Host.exec, run1, mid, why])
    have can : mid.reason ≠ .waiting := by simp only [mid, why]; split <;> simp_all
    obtain ⟨y, trace, mat, status⟩ := ih mid rfl joined can
    refine ⟨y, first.trans trace, ⟨?_, ?_, mat.live⟩, ?_⟩
    · simpa [mid, Host.unwind] using mat.log
    · simpa [Host.unwind, Host.exec, run1] using mat.raw
    · rw [status]
      cases how : x.reason <;> cases rc : closed r <;> simp [Host.unwind, mid, why, how, rc]

/-- Each index is a procedure ID in the single image, so the host control path
    cannot silently substitute another command or swap a success/failure edge. -/
private def HasCode (image : Image) (i : Nat) (live : List Resource) : Host.Program → Prop
  | [] => image[i]? = some (code (endProc live))
  | c :: cs => image[i]? = some (code (cmdProc live c (i+1))) ∧ HasCode image (i+1) (after live c) cs

private theorem hasCode (p : Host.Program) (prefixCodes : Image) (live : List Resource) :
    HasCode (prefixCodes ++ (procedures prefixCodes.length live p).map code) prefixCodes.length live p := by
  induction p generalizing prefixCodes live with
  | nil =>
    simp [HasCode, procedures, List.getElem?_append_right]
  | cons c cs ih =>
    constructor
    · simp [procedures, List.getElem?_append_right]
    · simpa [procedures, List.append_assoc] using ih (prefixCodes ++ [code (cmdProc live c (prefixCodes.length+1))]) (after live c)

def Observes (image : Image) (outcome : Disposition) (q : State) (y : Data) : Prop :=
  if outcome = .waiting then
    (∃ i, q = .active i 0 y ∧ y.reason = .next) ∨
    (∃ i op x c, q = .active i 3 y ∧ y.reason = .waiting ∧
      y.pendingIO = some (suspended (.call op) x c) ∧ Match x (Host.expand (.call op) x.machine.live c) y ∧
      image[i]? = some (code (cmdProc x.machine.live (.call op) (i+1))) ∧
      (Host.expand (.call op) x.machine.live c).outcome = .waiting)
  else q = .returned (decide (outcome = .next)) y ∧ y.reason = outcome

private def Continue (i : Nat) (f : Fragment) (y : Data) : State :=
  if f.outcome = .waiting then .active i 3 y
  else .active (if f.outcome = .next then i+1 else 0) 0 y

private def Advanced (image : Image) (closed : Resource → Bool) (i : Nat) (x : Data)
    (c : Command) (choice : Choice) : Prop :=
  let f := Host.expand c x.machine.live choice
  ∃ y, Walk closed image (.active i 0 x) (Continue i f y) ∧ Match x f y ∧ y.reason = f.outcome ∧
    (f.outcome = .waiting → y.pendingIO = some (suspended c x choice))

private theorem ordinary_run (cmd : Command) (plain : cmd ≠ .workers) (c : Choice) (x : Data)
    (found : image[i]? = some (code (cmdProc x.machine.live cmd (i+1))))
    (raw : Host.exec x.machine (Host.expand cmd x.machine.live c).actions = some m)
    (live : m.live = (Host.expand cmd x.machine.live c).remaining) :
    Advanced image closed i x cmd c := by
  let f := Host.expand cmd x.machine.live c
  let y := {x with
    machine := m
    log := x.log ++ f.actions
    reason := f.outcome
    pendingIO := if f.outcome = Disposition.waiting then some (suspended cmd x c) else none }
  change ∃ y, Walk closed image (.active i 0 x) (Continue i f y) ∧ Match x f y ∧ y.reason = f.outcome ∧ _
  have first : Walk closed image (.active i 0 x) (.active i (Language.pick (1,2) (decide (f.outcome = .next))) y) :=
    prim_step (op := .ordinary cmd) found (by simp [cmdProc, plain, code]) (turn := reply c)
      (by simp [effect, emit, f, y, reply, raw])
  refine ⟨y, ?_, ⟨rfl, raw, live⟩, rfl, fun wait => by change f.outcome = .waiting at wait; simp [y, wait]⟩
  by_cases h : f.outcome = .next
  · simp [h, Language.pick] at first
    simpa [h, Continue] using first.trans
      (tail_step (pc := 1) found (target := i+1) (by simp [cmdProc, plain, code]))
  · simp [h, Language.pick] at first
    have inspect := prim_step (pc := 2) (op := .isWaiting) (yes := 3) (no := 4) (x := y)
      found (by simp [cmdProc, plain, code]) (turn := admin) (closed := closed) (by rfl)
    by_cases paused : f.outcome = .waiting
    · simpa [Language.pick, Continue, paused, y] using first.trans inspect
    · have past : Walk closed image (.active i 2 y) (.active i 4 y) := by
        simpa [Language.pick, y, paused] using inspect
      simpa [Continue, h, paused] using (first.trans past).trans
        (tail_step (pc := 4) found (target := 0) (by simp [cmdProc, plain, code]))

private abbrev WorkersRun (image : Image) (closed : Resource → Bool) := ∀ i (x : Data) (c : Choice),
  image[i]? = some (code (workerProc x.machine.live (i+1))) →
  Host.usable Host.borrowed x.machine.live = true → x.machine.pending = [] →
  Advanced image closed i x .workers c

private theorem worker_run (image : Image) (closed : Resource → Bool) : WorkersRun image closed := by
  intro i x c found borrowing idle
  let stop := fun d => {x with reason := d}
  have terminal (d : Disposition) (fail : d = .failed ∨ d = .cancelled)
      (f : Host.expand .workers x.machine.live c = ⟨d,x.machine.live,[]⟩)
      (entry : effect closed .groupBegin x () (reply c).env = some (.next false (stop d) ())) :
      Advanced image closed i x .workers c := by
    have first : Walk closed image (.active i 0 x) (.active i 6 (stop d)) :=
      prim_step found (pc := 0) (op := .groupBegin) (by rfl) entry
    have final : Walk closed image (.active i 6 (stop d)) (.active 0 0 (stop d)) :=
      tail_step found (pc := 6) (by rfl)
    rcases fail with rfl | rfl <;>
      exact ⟨_, by simpa [Continue, f] using first.trans final,
        ⟨by simp [f, stop], by simp [f, Host.exec, stop], by simp [f, stop]⟩, by simp [f, stop], by simp [f]⟩
  by_cases cancelled : c.before = true
  · apply terminal .cancelled (.inr rfl) (by simp [Host.expand, cancelled])
    simp [effect, reply, cancelled, stop]
  cases clock : c.clockStarted with
  | false =>
    apply terminal .failed (.inl rfl) (by simp [Host.expand, cancelled, clock])
    simp [effect, reply, cancelled, clock, stop]
  | true =>
    let started := {x with worker := HostWorker.initial c.group.children}
    let group := HostWorker.drive (HostWorker.initial c.group.children) (HostWorker.choices c.group)
    let actions := (HostWorker.actions c.group).map Action.worker
    let drained := {x with worker := group.1, log := x.log ++ actions}
    let reason := Host.disposition ((HostWorker.status c.group).retain c.result)
    let y := {drained with reason}
    have first : Walk closed image (.active i 0 x) (.active i 1 started) :=
      prim_step found (pc := 0) (op := .groupBegin) (side := true) (by rfl) (turn := reply c)
        (by simp [effect, reply, cancelled, clock, started])
    obtain ⟨turns, steps, ran⟩ := worker_replay c.group x i (i+1) _ closed image found borrowing idle
    have loop : Walk closed image (.active i 1 started) (.active i 4 drained) := ⟨turns,steps⟩
    have result : Walk closed image (.active i 4 drained) (.active i (Language.pick (5,6) (decide (reason = .next))) y) :=
      prim_step found (pc := 4) (op := .groupEnd) (by rfl) (turn := reply c)
        (by simp [effect, reply, drained, group, HostWorker.closed, idle, y, reason, HostWorker.status])
    have defined : Host.expand .workers x.machine.live c = ⟨reason,x.machine.live,actions⟩ := by
      simp [Host.expand, cancelled, clock, reason, actions]
    have finished : reason ≠ .waiting := by
      dsimp [reason]; cases (HostWorker.status c.group).retain c.result <;> decide
    refine ⟨y, ?_, ⟨by simp [y, drained, defined], by simpa [y, drained, defined, actions] using ran, by simp [y, drained, defined]⟩, by simp [y, defined], by simp [defined, finished]⟩
    have sofar := (first.trans loop).trans result
    by_cases ok : reason = .next
    · simp [Language.pick, ok] at sofar
      simpa [Continue, defined, ok] using sofar.trans (tail_step found (pc := 5) (target := i+1) (by rfl))
    · simp [Language.pick, ok] at sofar
      simpa [Continue, defined, ok, finished] using sofar.trans (tail_step found (pc := 6) (target := 0) (by rfl))

private theorem program_run (p : Host.Program) (live : List Resource) (i : Nat)
    (layout : HasCode image i live p) (cleanup : image[0]? = some (code cleanupProc))
    (worker : WorkersRun image closed) (choices : List Choice) (x : Data)
    (owners : x.machine.live = live) (idle : x.machine.pending = [])
    (healthy : Host.Accounted x.machine) (ready : x.reason = .next)
    (accepted : Host.checkFrom live p = true) :
    let f := Host.lower p live choices closed
    ∃ q y, Walk closed image (.active i 0 x) q ∧ Match x f y ∧ Observes image f.outcome q y := by
  induction p generalizing i x choices live with
  | nil =>
    have enter : Walk closed image (.active i 0 x) (.active 0 0 x) := tail_step layout (by rfl)
    obtain ⟨y, trace, mat, reason⟩ := unwind_run cleanup closed x live owners idle (by simp [ready])
    have ended : (Host.unwind live .next closed).outcome ≠ .waiting := by
      simp [Host.unwind]; split <;> decide
    refine ⟨_, y, enter.trans trace, ?_, ?_⟩
    · simpa only [Host.lower, ready] using mat
    · have yr : y.reason = (Host.unwind live .next closed).outcome := by simpa [ready] using reason
      simp [Host.lower, Observes, ended, yr]
  | cons cmd tail ih =>
    obtain ⟨block, rest⟩ := layout
    cases choices with
    | nil => exact ⟨_, x, Walk.refl _, ⟨by simp [Host.lower], rfl, owners⟩, Or.inl ⟨i,rfl,ready⟩⟩
    | cons c cs =>
      let f := Host.expand cmd x.machine.live c
      have chk : Host.checkFrom x.machine.live (cmd :: tail) = true := owners ▸ accepted
      obtain ⟨middle, raw, held, empty, preserved, nextOK⟩ := Host.expand_safe cmd c x.machine tail chk healthy idle
      have layoutHere : image[i]? = some (code (cmdProc x.machine.live cmd (i+1))) := owners ▸ block
      have advanced : Advanced image closed i x cmd c := by
        by_cases wc : cmd = .workers
        · subst cmd
          exact worker i x c (by simpa [cmdProc] using layoutHere)
            (Bool.and_eq_true_iff.mp chk).1 idle
        · exact ordinary_run cmd wc c x layoutHere raw held
      obtain ⟨y, first, mat, reason, cursor⟩ := advanced
      change Walk closed image (.active i 0 x) (Continue i f y) at first
      change Match x f y at mat
      change y.reason = f.outcome at reason
      have same : y.machine = middle := by
        have both := mat.raw; rw [raw] at both; exact (Option.some.inj both).symm
      have sourceEq : Host.expand cmd live c = f := by simp [f, owners]
      have appendMatch {f2 : Fragment} {z : Data} (last : Match y f2 z) :
          Match x { f2 with actions := f.actions ++ f2.actions } z := by
        refine ⟨by simp [last.log, mat.log, f, List.append_assoc], ?_, last.live⟩
        simpa [f, Host.exec_append, mat.raw] using last.raw
      cases out : f.outcome with
      | next =>
        have expanded := Host.expanded_live cmd x.machine.live c out
        have nextLive : y.machine.live = after live cmd := by simpa [owners] using mat.live.trans expanded
        have tailOK := nextOK out
        rw [← same, nextLive] at tailOK
        obtain ⟨q, z, afterTrace, last, observed⟩ := ih _ _ rest cs y nextLive (same ▸ empty)
          (same ▸ preserved) (reason.trans out) tailOK
        have arr : f.remaining = after live cmd := by simpa [f, owners] using expanded
        refine ⟨q, z, first.trans (by simpa [Continue, out] using afterTrace), ?_, ?_⟩
        · simpa only [Host.lower, sourceEq, out, arr] using appendMatch last
        · simpa only [Host.lower, sourceEq, out, arr] using observed
      | waiting =>
        have rebuild : Fragment.mk .waiting f.remaining f.actions = f := by rw [← out]
        exact ⟨_, y, first,
          by simpa [Host.lower, sourceEq, out, rebuild] using mat,
          by
            simp only [Host.lower, sourceEq, out, Observes, if_pos rfl]
            obtain ⟨op, opEq, _, _, _⟩ := Host.expand_io_waiting out
            subst cmd
            exact Or.inr ⟨i,op,x,c, by simp [Continue, out], reason.trans out, cursor out, mat, layoutHere, out⟩⟩
      | failed | cancelled =>
        obtain ⟨z, cleanupTrace, last, stopped⟩ := unwind_run cleanup closed y f.remaining mat.live
          (same ▸ empty) (by simp [reason, out])
        have still : (Host.unwind f.remaining f.outcome closed).outcome = f.outcome := by simp [Host.unwind, out]
        have endReason := (by simpa only [reason] using stopped : z.reason = (Host.unwind f.remaining f.outcome closed).outcome)
        refine ⟨_, z, first.trans (by simpa [Continue, out] using cleanupTrace), ?_, ?_⟩
        · simpa only [Host.lower, sourceEq, out, reason] using appendMatch last
        · simp [Host.lower, sourceEq, out, Observes, Host.unwind, endReason, still]

/-- Compilation preserves every host observation for every accepted source
    program. The erased image is fixed before receiving any replies. -/
theorem compile_refines (program : Host.Program) (ok : Host.check program = true)
    (choices : List Choice) (closed : Resource → Bool) :
    let image := Language.erase (compile program)
    let f := Host.lower program [] choices closed
    ∃ q y, Walk closed image (.active 1 0 {}) q ∧ Match {} f y ∧ Observes image f.outcome q y := by
  dsimp only
  let image := Language.erase (compile program)
  have contains : HasCode image 1 [] program := hasCode program [code cleanupProc] []
  have accepted := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact program_run program [] 1 contains rfl (worker_run image closed) choices {} rfl rfl .rfl rfl accepted

/-- Each environment observation of the native-emitted batch has an execution
    in the erased common language. Independent custody transitions, the order
    of every action, and the success/failure/cancel verdict all agree. A finite
    tape that ends awaiting more I/O retains a reachable instruction, its live
    owners and the cursor from the original command. -/
theorem batch_refines (choices : List Choice) (closed : Resource → Bool) :
    let image := Language.erase (compile Host.batch)
    let f := Host.lower Host.batch [] choices closed
    ∃ q y, Walk closed image (.active 1 0 {}) q ∧ Match {} f y ∧ Observes image f.outcome q y :=
  compile_refines Host.batch Host.batch_checked choices closed

private theorem expand_resumed (op : Host.Primitive) (live : List Resource) (c : Choice)
    (later : List Host.Reply) (wait : (Host.expand (.call op) live c).outcome = .waiting) :
    let out := Host.transferFrom c.requestLimit c.transferSize 0 (c.replies ++ later)
    Host.expand (.call op) live {c with replies := c.replies ++ later} =
      ⟨out.outcome, live, op.uses.map Action.use ++ [.io c.transferSize out.attempts]⟩ := by
  obtain ⟨other, same, isIO, _, _⟩ := Host.expand_io_waiting wait
  cases same
  obtain ⟨before, result, size, limit, replies, clock, group⟩ := c
  rcases isIO with rfl | rfl | rfl <;> cases before <;> cases result <;> first | rfl | cases wait

/-- New replies extend the transfer in this same execution. The complete log
    still replays from the empty descriptor and child ledger at program entry. -/
def Resumable (image : Image) (closed : Resource → Bool) (q : State) (y : Data) : Prop :=
  ∃ (i : Nat) (op : Host.Primitive) (x : Data) (c : Choice),
    q = .active i 3 y ∧ (Host.expand (.call op) x.machine.live c).outcome = .waiting ∧
    ∀ chunks : List (List Host.Reply),
      let base := {y with log := (ioBase x op).log}
      let out := ioSnapshot base c.requestLimit c.transferSize (c.replies ++ chunks.flatten)
      let target := Language.Machine.active i (transferPC out.reason) out
      let source := Host.expand (.call op) x.machine.live {c with replies := c.replies ++ chunks.flatten}
      Language.run (runtime closed) image q () (ioTurns c.requestLimit c.transferSize c.replies chunks) =
          some (target, ()) ∧
        Walk closed image (.active 1 0 {}) target ∧ Host.exec {} out.log = some out.machine ∧
        Match x source out ∧ out.reason = source.outcome

/-- Exhausting the reply tape leaves either the next command unissued or an
    issued transfer resumable with any finite partition of later replies. -/
theorem waiting_resumes (program : Host.Program) (ok : Host.check program = true)
    (choices : List Choice) (closed : Resource → Bool)
    (waiting : (Host.lower program [] choices closed).outcome = .waiting) :
    let image := Language.erase (compile program)
    let f := Host.lower program [] choices closed
    ∃ q y, Walk closed image (.active 1 0 {}) q ∧ Match {} f y ∧
      ((∃ i, q = .active i 0 y ∧ y.reason = .next) ∨ Resumable image closed q y) := by
  obtain ⟨q, y, reached, global, obs⟩ := compile_refines program ok choices closed
  simp only [Observes, waiting, if_pos rfl] at obs
  refine ⟨q, y, reached, global, ?_⟩
  rcases obs with entry | ⟨i, op, x, c, site, reason, saved, mat, proc, source⟩
  · exact Or.inl entry
  · refine Or.inr ⟨i, op, x, c, site, source, ?_⟩
    intro chunks
    obtain ⟨stepped, raw⟩ := io_resume_witness (closed := closed) proc x y c chunks source reason saved mat.log mat.raw
    rw [← site] at stepped
    refine ⟨stepped, reached.trans ⟨_, stepped⟩, ?_, ?_⟩
    have logged : Host.exec {} y.log = some y.machine := by simpa [global.log] using global.raw
    obtain ⟨other, same, _, _, actions⟩ := Host.expand_io_waiting source
    cases same
    rw [mat.log, actions, ← List.append_assoc, Host.exec_append] at logged
    have prior : Host.exec {} (ioBase x op).log = some y.machine := by
      have replay := (Host.transfer_safe c.requestLimit c.transferSize c.replies (pos := 0) (by omega)).1
      cases before : Host.exec ({} : Host.Machine) (x.log ++ op.uses.map Action.use) with
      | none => simp [before] at logged
      | some m => simpa [ioBase, before, Host.exec, Host.perform, replay] using logged
    · exact io_snapshot_logged {} {y with log := (ioBase x op).log} c.requestLimit c.transferSize _ prior
    · simp only [expand_resumed op x.machine.live c chunks.flatten source]
      refine ⟨⟨by simp [ioSnapshot, ioBase, List.append_assoc], raw, ?_⟩, rfl⟩
      have original := (expand_resumed op x.machine.live c [] source)
      simp only [List.append_nil] at original
      have originalLive := congrArg Fragment.remaining original
      exact mat.live.trans originalLive

theorem batch_waiting_resumes (choices : List Choice) (closed : Resource → Bool)
    (waiting : (Host.lower Host.batch [] choices closed).outcome = .waiting) :
    let image := Language.erase (compile Host.batch)
    let f := Host.lower Host.batch [] choices closed
    ∃ q y, Walk closed image (.active 1 0 {}) q ∧ Match {} f y ∧
      ((∃ i, q = .active i 0 y ∧ y.reason = .next) ∨ Resumable image closed q y) :=
  waiting_resumes Host.batch Host.batch_checked choices closed waiting

end Colang.HostLanguage
