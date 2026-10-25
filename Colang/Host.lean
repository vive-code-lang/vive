import Colang.Resource
import Colang.HostWorker

/-! The Linux batch host. The native emitter consumes this source program. Resources
    acquired into the host scope stay registered until explicit release or scope exit. -/
namespace Colang.Host

inductive Resource where
  | inputFd | image | jobs | slots | team | encoded | outputFd
  deriving DecidableEq, Repr

inductive Primitive where
  | arguments | statInput | readImage | readCount | fillJobs | fillTeam
  | measureOutput | encodeOutput | writeOutput | report
  deriving DecidableEq, Repr

inductive Command where
  | acquire (r : Resource) | release (r : Resource)
  | call (op : Primitive) | workers
  deriving DecidableEq, Repr

abbrev Program := List Command

def batch : Program := [
  .call .arguments, .acquire .inputFd, .call .statInput, .acquire .image, .call .readImage,
  .release .inputFd, .call .readCount, .acquire .jobs, .call .fillJobs,
  .acquire .slots, .acquire .team, .call .fillTeam, .workers, .call .measureOutput,
  .acquire .encoded, .call .encodeOutput, .acquire .outputFd, .call .writeOutput,
  .release .outputFd, .call .report]

def borrowed : List Resource := [.image, .jobs, .slots, .team]

def Primitive.uses : Primitive → List Resource
  | .arguments | .report => []
  | .statInput => [.inputFd]
  | .readImage => [.inputFd, .image]
  | .readCount => [.image]
  | .fillJobs => [.jobs, .image]
  | .fillTeam => borrowed
  | .measureOutput => [.jobs, .slots]
  | .encodeOutput => [.jobs, .slots, .encoded]
  | .writeOutput => [.encoded, .outputFd]

def usable (need live : List Resource) : Bool := need.all (fun r => r ∈ live)

def checkFrom : List Resource → Program → Bool
  | _, [] => true
  | live, .acquire r :: rest => decide (r ∉ live) && checkFrom (r :: live) rest
  | live, .release r :: rest => decide (r ∈ live) && checkFrom (live.erase r) rest
  | live, .call op :: rest => usable op.uses live && checkFrom live rest
  | live, .workers :: rest => usable borrowed live && checkFrom live rest

/-- The batch front end has single-assignment setup stages. Each successful stage
    initializes the values read by its successors; acquiring storage alone is insufficient. -/
def Command.requires : Command → List Command
  | .acquire .inputFd => [.call .arguments]
  | .acquire .image => [.call .statInput]
  | .acquire .jobs => [.call .readCount]
  | .acquire .slots | .acquire .team => [.call .fillJobs]
  | .acquire .encoded => [.call .measureOutput]
  | .acquire .outputFd => [.call .encodeOutput]
  | .release _ | .call .arguments => []
  | .call .statInput => [.acquire .inputFd]
  | .call .readImage => [.call .statInput, .acquire .image]
  | .call .readCount => [.call .readImage]
  | .call .fillJobs => [.call .readCount, .acquire .jobs]
  | .call .fillTeam => [.call .fillJobs, .acquire .slots, .acquire .team]
  | .workers => [.call .fillTeam]
  | .call .measureOutput => [.workers]
  | .call .encodeOutput => [.call .measureOutput, .acquire .encoded]
  | .call .writeOutput => [.call .encodeOutput, .acquire .outputFd]
  | .call .report => [.call .writeOutput, .release .outputFd]

def prepared : List Command → Program → Bool
  | _, [] => true
  | established, c :: rest =>
    decide (c ∉ established) && c.requires.all (fun old => old ∈ established) &&
      prepared (c :: established) rest

private def accesses (scope : List (Option Resource)) (rs : List Resource) :
    Colang.Resource.Program :=
  rs.foldr (fun r body => .seq (.act (.use (scope.idxOf (some r)))) body) .skip

/-- Name resolution into scoped responsibility. An acquisition failure never installs
    the scope. A close consumes its slot before exposing a possible late I/O error. -/
def elaborate : List (Option Resource) → Program → Colang.Resource.Program
  | _, [] => .skip
  | ctx, .acquire r :: rest =>
      .branch .fail (.scope (some .auto) (elaborate (some r :: ctx) rest))
  | ctx, .release r :: rest =>
      let i := ctx.idxOf (some r)
      .seq (.act (.finish i)) (.branch .fail (elaborate (ctx.set i none) rest))
  | ctx, .call op :: rest =>
      .seq (accesses ctx op.uses) (.branch .fail (elaborate ctx rest))
  | ctx, .workers :: rest =>
      .seq (accesses ctx borrowed) (.branch .fail (elaborate ctx rest))

def check (p : Program) : Bool :=
  prepared [] p && checkFrom [] p && Colang.Resource.accepts (elaborate [] p)

set_option maxRecDepth 10000 in
theorem batch_checked : check batch = true := by decide

example : check [.acquire .image, .call .readCount] = false := by decide

theorem resource_receipts (p : Program) (accepted : check p = true) (choices : Colang.Resource.Oracle) :
    ∃ k t, Colang.Resource.run (elaborate [] p) {} choices = some (k, t) ∧ t.slots = [] ∧
      (t.receipts.map Colang.Resource.Receipt.id).Perm (List.range t.nextId) := by
  exact Colang.Resource.closed_exactly_once _ (Bool.and_eq_true_iff.mp accepted).2 choices

private theorem prepared_cut (initial done rest : Program) (cmd : Command)
    (ok : prepared initial (done ++ cmd :: rest) = true) :
    cmd ∉ done ++ initial ∧ ∀ needed ∈ cmd.requires, needed ∈ done ++ initial := by
  induction done generalizing initial with
  | nil =>
    simpa [prepared] using (Bool.and_eq_true_iff.mp (by
      simpa only [List.nil_append, prepared] using ok :
        ((decide (cmd ∉ initial) && cmd.requires.all (fun x => x ∈ initial)) &&
          prepared (cmd :: initial) rest) = true)).1
  | cons first done ih =>
    have later : prepared (first :: initial) (done ++ cmd :: rest) = true :=
      (Bool.and_eq_true_iff.mp (by simpa only [List.cons_append, prepared] using ok :
        ((decide (first ∉ initial) && first.requires.all (fun x => x ∈ initial)) &&
          prepared (first :: initial) (done ++ cmd :: rest)) = true)).2
    have cut := ih (first :: initial) later
    simpa [List.mem_append, or_left_comm] using cut

/-- Every dependency precedes the command on the only continuing path. A failed
    prerequisite takes the unwind edge in lower and never establishes its value. -/
theorem dependencies_precede {before after : Program} {cmd : Command}
    (ok : check (before ++ cmd :: after) = true) :
    cmd ∉ before ∧ ∀ needed ∈ cmd.requires, needed ∈ before := by
  have ordered := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  simpa using prepared_cut [] before after cmd ordered

inductive Disposition where
  | next | failed | cancelled | waiting
  deriving DecidableEq, Repr

inductive Reply where
  | interrupted | count (n : Nat) | error | cancel
  deriving DecidableEq, Repr

structure Attempt where
  offset : Nat
  requested : Nat
  reply : Reply
  deriving DecidableEq, Repr

structure Transfer where
  outcome : Disposition
  cursor : Nat
  attempts : List Attempt
  deriving DecidableEq, Repr

/-- Maximum per-call transfer supplied by the actual LP64 adapter. Any positive
    limit works; the correctness proof never assumes a single syscall fills the buffer. -/
def transferFrom (limit total pos : Nat) (replies : List Reply) : Transfer :=
  if pos = total then ⟨.next, pos, []⟩ else
    match replies with
    | [] => ⟨.waiting, pos, []⟩
    | reply :: rest =>
      let req := min limit (total - pos)
      let next := match reply with
        | .interrupted => transferFrom limit total pos rest
        | .count n => if 0 < n ∧ n ≤ req then transferFrom limit total (pos+n) rest
                      else ⟨.failed, pos, []⟩
        | .error => ⟨.failed, pos, []⟩
        | .cancel => ⟨.cancelled, pos, []⟩
      { next with attempts := ⟨pos, req, reply⟩ :: next.attempts }

/-- The raw user/kernel boundary validates the address and extent of each attempt.
    EINTR consumes no bytes. A short count advances the next attempt's address. -/
def replayIo (total pos : Nat) : List Attempt → Option Nat
  | [] => some pos
  | a :: rest =>
      if a.offset ≠ pos ∨ a.requested > total - pos then none
      else match a.reply with
      | .interrupted => replayIo total pos rest
      | .count n =>
        if 0 < n ∧ n ≤ a.requested then replayIo total (pos+n) rest
        else if rest.isEmpty then some pos else none
      | .error | .cancel => if rest.isEmpty then some pos else none

theorem transfer_safe (limit total : Nat) (rs : List Reply) {pos : Nat} (start : pos ≤ total) :
    let t := transferFrom limit total pos rs
    replayIo total pos t.attempts = some t.cursor ∧ pos ≤ t.cursor ∧ t.cursor ≤ total ∧
      (t.outcome = .next → t.cursor = total) := by
  induction rs generalizing pos with
  | nil =>
    by_cases full : pos = total <;> simp [transferFrom, replayIo, full, start]
  | cons reply rest ih =>
    by_cases full : pos = total
    · simp [transferFrom, replayIo, full, start]
    · have req := Nat.min_le_right limit (total - pos)
      cases reply with
      | interrupted => simpa [transferFrom, full, replayIo, req] using ih start
      | error | cancel => simp [transferFrom, full, replayIo, req, start]
      | count n =>
        by_cases ok : 0 < n ∧ n ≤ min limit (total - pos)
        · have step : pos+n ≤ total := by omega
          obtain ⟨replayed, lower, upper, done⟩ := ih step
          exact ⟨by simpa [transferFrom, full, replayIo, req, ok] using replayed,
            by simpa [transferFrom, full, ok] using Nat.le_trans (Nat.le_add_right pos n) lower,
            by simpa [transferFrom, full, ok] using upper,
            by simpa [transferFrom, full, ok] using done⟩
        · simp [transferFrom, full, replayIo, req, ok, start]

theorem interrupted_retries (limit total pos : Nat) (room : pos < total) (rest : List Reply) :
    transferFrom limit total pos (.interrupted :: rest) =
      let t := transferFrom limit total pos rest
      { t with attempts := ⟨pos, min limit (total-pos), .interrupted⟩ :: t.attempts } := by
  simp [transferFrom, Nat.ne_of_lt room]

theorem transfer_resume (limit total pos : Nat) (first later : List Reply)
    (wait : (transferFrom limit total pos first).outcome = .waiting) :
    let before := transferFrom limit total pos first
    let more := transferFrom limit total before.cursor later
    transferFrom limit total pos (first ++ later) =
      { more with attempts := before.attempts ++ more.attempts } := by
  induction first generalizing pos with
  | nil =>
    by_cases full : pos = total
    · simp [transferFrom, full] at wait
    · simp [transferFrom, full]
  | cons reply rest ih =>
    by_cases full : pos = total
    · simp [transferFrom, full] at wait
    · cases reply with
      | error | cancel => simp [transferFrom, full] at wait
      | interrupted =>
        simp only [transferFrom, full, ↓reduceIte] at wait
        simp [transferFrom, full, ih pos wait]
      | count n =>
        by_cases valid : 0 < n ∧ n ≤ min limit (total-pos)
        · simp only [transferFrom, full, valid, ↓reduceIte] at wait
          simp [transferFrom, full, valid, ih (pos+n) wait]
        · simp [transferFrom, full, valid] at wait

/-- Independent replay can resume at exactly the cursor selected by a waiting prefix. -/
theorem replay_after_wait (limit total pos : Nat) (rs : List Reply)
    (wait : (transferFrom limit total pos rs).outcome = .waiting) (suffix : List Attempt) :
    let t := transferFrom limit total pos rs
    replayIo total pos (t.attempts ++ suffix) = replayIo total t.cursor suffix := by
  induction rs generalizing pos with
  | nil =>
    by_cases full : pos = total <;> simp_all [transferFrom]
  | cons r rs ih =>
    by_cases full : pos = total
    · simp [transferFrom, full] at wait
    have req := Nat.min_le_right limit (total-pos)
    cases r with
    | error | cancel => simp [transferFrom, full] at wait
    | interrupted =>
      simp [transferFrom, full] at wait
      simpa [transferFrom, full, replayIo, Nat.not_lt_of_ge req] using ih pos wait
    | count n =>
      by_cases ok : 0 < n ∧ n ≤ min limit (total-pos)
      · simp [transferFrom, full, ok] at wait
        simpa [transferFrom, full, replayIo, Nat.not_lt_of_ge req, ok] using ih (pos+n) wait
      · simp [transferFrom, full, ok] at wait

structure Choice where
  /-- A cancellation poll before this command. -/
  before : Bool := false
  result : HostWorker.Status := .success
  transferSize : Nat := 0
  requestLimit : Nat := 2^63 - 1
  replies : List Reply := []
  clockStarted : Bool := true
  group : HostWorker.Choice

def disposition : HostWorker.Status → Disposition
  | .success => .next
  | .failure => .failed
  | .cancel => .cancelled

@[simp] theorem disposition_ne_wait (status : HostWorker.Status) : disposition status ≠ .waiting := by
  cases status <;> decide

inductive Action where
  | acquire (r : Resource)
  | release (r : Resource)
  | use (r : Resource)
  | worker (e : HostWorker.Event)
  | io (total : Nat) (attempts : List Attempt)

structure Fragment where
  outcome : Disposition
  remaining : List Resource
  actions : List Action

private def expandCall (op : Primitive) (live : List Resource) (c : Choice) : Fragment :=
  let uses := op.uses.map Action.use
  if (op = .readImage ∨ op = .writeOutput ∨ op = .report) ∧ c.result = .success then
    let tr := transferFrom c.requestLimit c.transferSize 0 c.replies
    ⟨tr.outcome, live, uses ++ [.io c.transferSize tr.attempts]⟩
  else ⟨disposition c.result, live, uses⟩

def expand (cmd : Command) (live : List Resource) (c : Choice) : Fragment :=
  if c.before then ⟨.cancelled, live, []⟩ else
  match cmd with
  | .acquire r => match c.result with
      | .success => ⟨.next, r :: live, [.acquire r]⟩
      | .failure => ⟨.failed, live, []⟩
      | .cancel => ⟨.cancelled, live, []⟩
  | .release r => ⟨disposition c.result, live.erase r, [.release r]⟩
  | .call op => expandCall op live c
  | .workers =>
    if c.clockStarted then
      ⟨disposition ((HostWorker.status c.group).retain c.result), live,
        (HostWorker.actions c.group).map Action.worker⟩
    else ⟨.failed, live, []⟩

def liveAfter (live : List Resource) : Command → List Resource
  | .acquire r => r :: live
  | .release r => live.erase r
  | _ => live

theorem expanded_live (cmd : Command) (live : List Resource) (c : Choice)
    (next : (expand cmd live c).outcome = .next) :
    (expand cmd live c).remaining = liveAfter live cmd := by
  cases cmd <;> cases stop : c.before <;> cases result : c.result <;>
    simp_all [expand, expandCall, disposition, liveAfter] <;> (split <;> simp_all)

theorem expand_io_waiting {cmd : Command} {live : List Resource} {c : Choice}
    (wait : (expand cmd live c).outcome = .waiting) :
    ∃ op, cmd = .call op ∧ (op = .readImage ∨ op = .writeOutput ∨ op = .report) ∧
      (transferFrom c.requestLimit c.transferSize 0 c.replies).outcome = .waiting ∧
      (expand cmd live c).actions = op.uses.map Action.use ++
        [.io c.transferSize (transferFrom c.requestLimit c.transferSize 0 c.replies).attempts] := by
  cases stop : c.before <;> simp [expand, stop] at wait
  cases cmd with
  | acquire r => cases result : c.result <;> simp [result] at wait
  | release r => exact False.elim (disposition_ne_wait _ wait)
  | workers => cases timed : c.clockStarted <;> simp [timed] at wait
  | call op =>
    by_cases io : (op = .readImage ∨ op = .writeOutput ∨ op = .report) ∧ c.result = .success
    · simp [expandCall, io] at wait
      exact ⟨op, rfl, io.1, wait, by simp [expand, stop, expandCall, io]⟩
    · simp [expandCall, io] at wait

/-- Automatic close failures preserve the primary failure or cancellation. Linux consumes
    a valid descriptor on a terminal close attempt, including late errors. -/
def unwind (live : List Resource) (reason : Disposition) (closed : Resource → Bool) : Fragment :=
  let outcome := if reason = .next && !live.all closed then .failed else reason
  ⟨outcome, [], live.map Action.release⟩

/-- A finite environment may run out of command choices or syscall replies. In that case
    we observe a prefix. The awaiting scope still owns its storage. -/
def lower (p : Program) (live : List Resource) (oracle : List Choice)
    (closed : Resource → Bool := fun _ => true) : Fragment :=
  match p, oracle with
  | [], _ => unwind live .next closed
  | _ :: _, [] => ⟨.waiting, live, []⟩
  | cmd :: tail, c :: rest =>
    let head := expand cmd live c
    let last := match head.outcome with
      | .next => lower tail head.remaining rest closed
      | .failed | .cancelled => unwind head.remaining head.outcome closed
      | .waiting => ⟨.waiting, head.remaining, []⟩
    { last with actions := head.actions ++ last.actions }

/-- Untyped host machine. Releasing borrowed storage with any outstanding worker,
    overwriting an allocation, or joining a nonexistent handle can all fail. -/
structure Machine where
  live : List Resource := []
  acquired : List Resource := []
  released : List Resource := []
  pending : List Nat := []
  deriving DecidableEq, Repr

def perform (m : Machine) : Action → Option Machine
  | .acquire r => if r ∈ m.live then none
      else some { m with live := r :: m.live, acquired := r :: m.acquired }
  | .release r =>
    if r ∈ m.live ∧ (r ∉ borrowed ∨ m.pending = []) then
      some { m with live := m.live.erase r, released := r :: m.released }
    else none
  | .use r => if r ∈ m.live then some m else none
  | .worker e => do
    if !usable borrowed m.live then none else
      let pending ← HostWorker.tick m.pending e
      return { m with pending }
  | .io total attempts => (replayIo total 0 attempts).map (fun _ => m)

def exec (m : Machine) : List Action → Option Machine
  | [] => some m
  | op :: rest => (perform m op).bind (fun next => exec next rest)

def Accounted (m : Machine) : Prop := (m.live ++ m.released).Perm m.acquired

theorem exec_append (m : Machine) (xs ys : List Action) :
    exec m (xs ++ ys) = (exec m xs).bind (fun t => exec t ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases e : perform m x <;> simp [exec, e, ih]

theorem uses_exec (m : Machine) (rs : List Resource) (haveAll : usable rs m.live = true) :
    exec m (rs.map Action.use) = some m := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [usable] at haveAll
    simp [exec, perform, haveAll.1, ih (by simpa [usable] using haveAll.2)]

theorem worker_exec (m : Machine) (es : List HostWorker.Event) (p : List Nat)
    (haveAll : usable borrowed m.live = true) (ran : HostWorker.run m.pending es = some p) :
    exec m (es.map Action.worker) = some {m with pending := p} := by
  induction es generalizing m with
  | nil => simpa [HostWorker.run, exec] using congrArg (fun ps => some { m with pending := ps }) (Option.some.inj ran)
  | cons e es ih =>
    cases tick : HostWorker.tick m.pending e with
    | none => simp [HostWorker.run, tick] at ran
    | some ps =>
      have more : HostWorker.run ps es = some p := by simpa [HostWorker.run, tick] using ran
      simpa [exec, perform, haveAll, tick] using ih { m with pending := ps } haveAll more

private theorem release_accounted (m : Machine) (r : Resource) (present : r ∈ m.live) (acc : Accounted m) :
    Accounted { m with live := m.live.erase r, released := r :: m.released } := by
  exact List.perm_middle.trans (((List.perm_cons_erase present).symm.append_right _).trans acc)

/-- Every successful raw action preserves unique live names and the multiset
    accounting for acquisitions, including events inside a source instruction. -/
private theorem perform_ledger {m next : Machine} {a : Action} (unique : m.live.Nodup)
    (acc : Accounted m) (ran : perform m a = some next) : next.live.Nodup ∧ Accounted next := by
  cases a with
  | acquire r =>
    simp only [perform] at ran
    split at ran <;> cases ran
    rename_i fresh
    exact ⟨List.nodup_cons.mpr ⟨fresh, unique⟩, List.Perm.cons r acc⟩
  | release r =>
    simp only [perform] at ran
    split at ran <;> cases ran
    rename_i safe
    exact ⟨unique.erase r, release_accounted m r safe.1 acc⟩
  | use r =>
    simp only [perform] at ran
    split at ran <;> cases ran
    exact ⟨unique, acc⟩
  | worker e =>
    simp only [perform] at ran
    split at ran
    · contradiction
    · simp [Option.bind_eq_some] at ran
      obtain ⟨_, _, rfl⟩ := ran
      exact ⟨unique, acc⟩
  | io total attempts =>
    cases raw : replayIo total 0 attempts <;> simp [perform, raw] at ran
    cases ran
    exact ⟨unique, acc⟩

theorem exec_ledger {m next : Machine} {as : List Action} (unique : m.live.Nodup)
    (acc : Accounted m) (ran : exec m as = some next) : next.live.Nodup ∧ Accounted next := by
  induction as generalizing m with
  | nil =>
    cases ran
    exact ⟨unique, acc⟩
  | cons a as ih =>
    cases step : perform m a <;> simp [exec, step] at ran
    have h := perform_ledger unique acc step
    exact ih h.1 h.2 ran

private theorem expandCall_exec (op : Primitive) (m : Machine) (c : Choice)
    (allowed : usable op.uses m.live = true) :
    exec m (expandCall op m.live c).actions = some m := by
  have uses := uses_exec m op.uses allowed
  by_cases io : (op = .readImage ∨ op = .writeOutput ∨ op = .report) ∧ c.result = .success
  · have tr := (transfer_safe c.requestLimit c.transferSize c.replies (pos := 0) (by omega)).1
    simp [expandCall, io, exec_append, uses, exec, perform, tr]
  · simpa [expandCall, io] using uses

/-- Any one checked source command lowers to fault-free raw actions. Its returned
    context agrees with the machine, including late-close errors, and can check the
    continuation on success. A completed worker group returns every borrowed resource. -/
theorem expand_safe (cmd : Command) (c : Choice) (m : Machine) (tail : Program)
    (allowed : checkFrom m.live (cmd :: tail) = true) (acc : Accounted m) (joined : m.pending = []) :
    let f := expand cmd m.live c
    ∃ next, exec m f.actions = some next ∧ next.live = f.remaining ∧ next.pending = [] ∧
      Accounted next ∧ (f.outcome = .next → checkFrom next.live tail = true) := by
  by_cases stopped : c.before = true
  · exact ⟨m, by simp [expand, stopped, exec], by simp [expand, stopped], joined, acc,
      by simp [expand, stopped]⟩
  cases cmd with
  | acquire r =>
    simp [checkFrom] at allowed
    cases result : c.result with
    | success =>
      refine ⟨{ m with live := r :: m.live, acquired := r :: m.acquired }, ?_,
        by simp [expand, stopped, result], joined, ?_, ?_⟩
      · simp [expand, stopped, result, exec, perform, allowed.1]
      · exact List.Perm.cons r acc
      · simpa [expand, stopped, result] using allowed.2
    | failure | cancel =>
      exact ⟨m, by simp [expand, stopped, result, exec], by simp [expand, stopped, result],
        joined, acc, by simp [expand, stopped, result]⟩
  | release r =>
    simp [checkFrom] at allowed
    exact ⟨{ m with live := m.live.erase r, released := r :: m.released },
      by simp [expand, stopped, perform, exec, allowed.1, joined],
      by simp [expand, stopped], joined, release_accounted m r allowed.1 acc, fun _ => allowed.2⟩
  | call op =>
    simp only [checkFrom, Bool.and_eq_true] at allowed
    exact ⟨m, by simpa [expand, stopped] using expandCall_exec op m c allowed.1,
      by simp [expand, expandCall, stopped]; split <;> rfl, joined, acc, fun _ => allowed.2⟩
  | workers =>
    simp only [checkFrom, Bool.and_eq_true] at allowed
    cases timed : c.clockStarted with
    | false =>
      exact ⟨m, by simp [expand, stopped, timed, exec], by simp [expand, stopped, timed], joined,
        acc, fun _ => allowed.2⟩
    | true =>
      have fenced := worker_exec m (HostWorker.actions c.group) [] allowed.1
        (by simpa [joined] using HostWorker.balanced c.group)
      exact ⟨{ m with pending := [] }, by simpa [expand, stopped, timed] using fenced,
        by simp [expand, stopped, timed], rfl, acc, fun _ => allowed.2⟩

private theorem cleanup_exec (live : List Resource) (m : Machine) (eq : m.live = live)
    (acc : Accounted m) (joined : m.pending = []) :
    ∃ next, exec m (live.map Action.release) = some next ∧ next.live = [] ∧
      next.pending = [] ∧ Accounted next := by
  induction live generalizing m with
  | nil => exact ⟨m, rfl, eq, joined, acc⟩
  | cons r rs ih =>
    have present : r ∈ m.live := by simp [eq]
    let t := { m with live := m.live.erase r, released := r :: m.released }
    have live' : t.live = rs := by simp [t, eq]
    obtain ⟨next, more, empty, idle, good⟩ := ih t live' (release_accounted m r present acc) joined
    exact ⟨next, by simpa [exec, perform, present, joined, t] using more, empty, idle, good⟩

theorem lower_safe (p : Program) (m : Machine) (oracle : List Choice) (closed : Resource → Bool)
    (ok : checkFrom m.live p = true) (acc : Accounted m) (joined : m.pending = []) :
    let f := lower p m.live oracle closed
    ∃ next, exec m f.actions = some next ∧ next.live = f.remaining ∧ next.pending = [] ∧
      Accounted next ∧ (f.outcome ≠ .waiting → next.live = []) := by
  induction p generalizing m oracle with
  | nil =>
    obtain ⟨next, raw, empty, idle, good⟩ := cleanup_exec m.live m rfl acc joined
    exact ⟨next, raw, empty, idle, good, fun _ => empty⟩
  | cons cmd tail ih =>
    cases oracle with
    | nil => exact ⟨m, rfl, rfl, joined, acc, by simp [lower]⟩
    | cons c cs =>
      obtain ⟨middle, raw, live, idle, good, restOK⟩ := expand_safe cmd c m tail ok acc joined
      cases outcome : (expand cmd m.live c).outcome with
      | next =>
        obtain ⟨out, after, outLive, done, allDone, held⟩ := ih middle cs (restOK outcome) good idle
        exact ⟨out, by simpa [lower, outcome, exec_append, raw, ← live] using after,
          by simpa [lower, outcome, ← live] using outLive, done, allDone,
          by simpa [lower, outcome, ← live] using held⟩
      | failed | cancelled =>
        obtain ⟨out, after, empty, done, allDone⟩ := cleanup_exec _ middle live good idle
        exact ⟨out, by simpa [lower, outcome, exec_append, raw, unwind] using after,
          by simpa [lower, outcome, unwind] using empty, done, allDone, fun _ => empty⟩
      | waiting =>
        exact ⟨middle, by simpa [lower, outcome] using raw, by simpa [lower, outcome] using live,
          idle, good, by simp [lower, outcome]⟩

theorem checked_host (p : Program) (ok : check p = true) (choices : List Choice)
    (closed : Resource → Bool := fun _ => true) :
    let f := lower p [] choices closed
    ∃ m, exec {} f.actions = some m ∧ m.live = f.remaining ∧ m.pending = [] ∧
      Accounted m ∧ (f.outcome ≠ .waiting → m.live = [] ∧ m.released.Perm m.acquired) := by
  have chk := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  obtain ⟨m, raw, held, idle, good, exit⟩ := lower_safe p {} choices closed chk List.Perm.nil rfl
  refine ⟨m, raw, held, idle, good, fun finished => ⟨exit finished, ?_⟩⟩
  simpa [Accounted, exit finished] using good

def Pinned (m : Machine) : Prop :=
  ∀ id ∈ m.pending, ∀ r ∈ borrowed, r ∈ m.live

private theorem pin_step {m next : Machine} {a : Action} (pins : Pinned m)
    (ran : perform m a = some next) : Pinned next := by
  cases a with
  | acquire r =>
    simp only [perform] at ran
    split at ran <;> cases ran
    exact fun id hi s hs => List.mem_cons_of_mem _ (pins id hi s hs)
  | release r =>
    simp only [perform] at ran
    split at ran <;> cases ran
    rename_i safe
    intro id hi s hs
    rcases safe.2 with outside | done
    · have different : s ≠ r := by rintro rfl; exact outside hs
      exact (List.mem_erase_of_ne different).mpr (pins id hi s hs)
    · simp [done] at hi
  | use r =>
    simp only [perform] at ran
    split at ran <;> cases ran
    exact pins
  | worker e =>
    simp only [perform] at ran
    split at ran
    · contradiction
    · rename_i ok
      simp [Option.bind_eq_some] at ran
      obtain ⟨_, _, rfl⟩ := ran
      simp [usable] at ok
      exact fun _ _ r hr => ok r hr
  | io size attempts =>
    cases h : replayIo size 0 attempts <;> simp [perform, h] at ran
    cases ran
    exact pins

theorem exec_pinned {m next : Machine} {xs : List Action} (pins : Pinned m)
    (ran : exec m xs = some next) : Pinned next := by
  induction xs generalizing m with
  | nil =>
    simp [exec] at ran
    cases ran
    exact pins
  | cons x xs ih =>
    cases step : perform m x <;> simp [exec, step] at ran
    exact ih (pin_step pins step) ran

/-- This quantifies over cuts *inside* worker expansion, including arbitrary many
    successful child starts before failure and outstanding children partway through
    joining. Each child's input, scratch, team and job table are still allocated. -/
theorem checked_prefix_pins (p : Program) (ok : check p = true) (choices : List Choice)
    (closed : Resource → Bool) (xs ys : List Action)
    (cut : (lower p [] choices closed).actions = xs ++ ys) :
    ∃ middle, exec {} xs = some middle ∧ Pinned middle := by
  obtain ⟨_, ran, _⟩ := checked_host p ok choices closed
  rw [cut, exec_append] at ran
  cases prefixRun : exec {} xs with
  | none => simp [prefixRun] at ran
  | some mid => exact ⟨mid, rfl, exec_pinned (by simp [Pinned]) prefixRun⟩

theorem pending_prohibits_free (m : Machine) {r : Resource} (borrow : r ∈ borrowed)
    (active : m.pending ≠ []) : perform m (.release r) = none := by
  simp [perform, borrow, active]

/-- Includes finite prefixes of a group which may wait forever on a join. A missing
    receipt leaves the actual child ID in the host ledger and its backing allocated. -/
theorem arbitrary_worker_prefix (m : Machine) (children : Nat) (turns : List HostWorker.Turn)
    (backing : usable borrowed m.live = true) (idle : m.pending = []) :
    let observed := HostWorker.drive (HostWorker.initial children) turns
    ∃ next, exec m (observed.2.map Action.worker) = some next ∧
      next.pending = observed.1.live ∧ next.live = m.live ∧
      (next.pending ≠ [] → ∀ r ∈ borrowed, perform next (.release r) = none) := by
  let seen := HostWorker.drive (HostWorker.initial children) turns
  have traced : HostWorker.run m.pending seen.2 = some seen.1.live := by
    simpa [seen, idle] using HostWorker.drive_ledger (HostWorker.initial children) turns
  exact ⟨{ m with pending := seen.1.live }, worker_exec m _ _ backing traced, rfl, rfl,
    fun live r part => pending_prohibits_free _ part live⟩

namespace Example

private def choice (children := 3) : Choice := { group := { children } }

private def trace (vary : Command → Choice) := batch.map vary

private def observe (choices : List Choice) :=
  let f := lower batch [] choices
  (f.outcome, (exec {} f.actions).map (fun m => (m.released, m.pending)))

-- Allocation of scratch fails after input was explicitly closed. Only installed
-- resources appear on the release log, including that earlier descriptor.
example : observe (trace (fun cmd => if cmd = .acquire .slots then
    { choice with result := .failure } else choice)) =
    (.failed, some ([.image, .jobs, .inputFd], [])) := by decide

-- Stop during startup after two successful child starts. Output never opens.
example : observe (trace (fun cmd => if cmd = .workers then
    { group := { children := 4, admission := fun i => if i = 3 then .cancel else .success } }
    else choice)) = (.cancelled, some ([.image, .jobs, .slots, .team, .inputFd], [])) := by decide

-- A late explicit close error still consumes the output descriptor once.
example : observe (trace (fun cmd => if cmd = .release .outputFd then
    { choice with result := .failure } else choice)) =
    (.failed, some ([.image, .jobs, .slots, .team, .encoded, .outputFd, .inputFd], [])) := by decide

-- A broken raw implementation frees scratch before joining a child.
example : exec { live := borrowed } [.worker (.start 1), .release .slots] = none := by decide

-- Two actual short transfers with interruptions. Their requested suffixes
-- begin at 0, 0, 2, and 2. The final positive reply covers the missing suffix.
example : transferFrom 8 7 0 [.interrupted, .count 2, .interrupted, .count 5] =
    ⟨.next, 7, [⟨0, 7, .interrupted⟩, ⟨0, 7, .count 2⟩, ⟨2, 5, .interrupted⟩, ⟨2, 5, .count 5⟩]⟩ := rfl

-- The input descriptor and buffer stay registered after a partial read which is still waiting.
example : observe (trace (fun cmd => if cmd = .call .readImage then
    { choice with transferSize := 7, replies := [.count 2, .interrupted] } else choice)) =
    (.waiting, some ([], [])) := by decide

example : (lower batch [] (trace (fun cmd => if cmd = .call .readImage then
    { choice with transferSize := 7, replies := [.count 2, .interrupted] } else choice))).remaining =
    [.image, .inputFd] := by decide

end Example

end Colang.Host
