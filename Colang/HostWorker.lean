import Std

/-!
The scoped worker group starts children 1 through n and does foreground work
on lane 0 only after every start succeeds. Once admission ends, it joins each
child it actually started, in ascending order. Returning from a join with no
receipt leaves the same child outstanding. An adapter that cannot establish
whether a join succeeded must stay pending or fail-stop. The native POSIX
adapter fail-stops on a pthread_join error.

Each child may continue using its borrowed storage until its join receipt.
This controller records foreground dispatch and custody transitions. Execution
of a child's index loop is covered separately.
-/
namespace Colang.HostWorker

inductive Stage where
  | startChildren | foreground | joinStarted
  deriving DecidableEq, Repr

/-- The scoped worker body, shared by the interpreter and native emitter. -/
def control : List Stage := [.startChildren, .foreground, .joinStarted]

inductive Status where
  | success | failure | cancel
  deriving DecidableEq, Repr

def Status.retain : Status → Status → Status
  | .success, next => next
  | first, _ => first

inductive Event where
  | start (lane : Nat)
  | startStopped (lane : Nat) (why : Status)
  | work (lane : Nat) (result : Status)
  | join (lane : Nat)
  | joinPending (lane : Nat) (why : Status)
  deriving DecidableEq, Repr

/-- The raw ledger knows which positive child IDs have been published. It
    detects joins on absent IDs and work on a child after it has been joined. -/
def tick (live : List Nat) : Event → Option (List Nat)
  | .start i => if i ≠ 0 ∧ i ∉ live then some (live ++ [i]) else none
  | .startStopped i _ => if i ≠ 0 ∧ i ∉ live then some live else none
  | .work i _ => if i = 0 ∨ i ∈ live then some live else none
  | .join i => if i ∈ live then some (live.erase i) else none
  | .joinPending i _ => if i ∈ live then some live else none

def run (live : List Nat) : List Event → Option (List Nat)
  | [] => some live
  | e :: es => (tick live e).bind (run · es)

inductive Mode where
  | spawning | working | joining | done
  deriving DecidableEq, Repr

/-- In either loop, `afterNext` is the number remaining after the next
    iteration. A join cursor always designates an outstanding handle. -/
inductive Cursor where
  | spawning (started afterNext : Nat)
  | working (started : Nat)
  | joining (joined afterNext : Nat)
  | done (joined : Nat)
  deriving DecidableEq, Repr

structure State where
  cursor : Cursor
  outcome : Status
  deriving DecidableEq, Repr

def State.mode (s : State) : Mode :=
  match s.cursor with
  | .spawning .. => .spawning
  | .working _ => .working
  | .joining .. => .joining
  | .done _ => .done

def State.started (s : State) : Nat :=
  match s.cursor with
  | .spawning n _ | .working n | .done n => n
  | .joining j k => j + (k + 1)

def State.joined (s : State) : Nat :=
  match s.cursor with
  | .spawning .. | .working _ => 0
  | .joining j _ | .done j => j

def State.live (s : State) : List Nat :=
  match s.cursor with
  | .spawning n _ | .working n => List.range' 1 n
  | .joining j k => List.range' (j + 1) (k + 1)
  | .done _ => []

private def startOrWork (started : Nat) : Nat → Cursor
  | 0 => .working started
  | k + 1 => .spawning started k

private def joinOrDone (joined : Nat) : Nat → Cursor
  | 0 => .done joined
  | k + 1 => .joining joined k

def initial (children : Nat) : State := ⟨startOrWork 0 children, .success⟩

inductive Turn where
  | answer (result : Status)
  | wait
  deriving DecidableEq, Repr

/-- Each turn observes at most one result from the environment. In join mode
    only a positive receipt permits advancing past the current lane. -/
def step (s : State) : Turn → State × Option Event
  | .wait => (s, none)
  | .answer result =>
    match s.cursor with
    | .spawning n k =>
      match result with
      | .success => (⟨startOrWork (n + 1) k, s.outcome⟩, some (.start (n + 1)))
      | why => (⟨joinOrDone 0 n, s.outcome.retain why⟩, some (.startStopped (n + 1) why))
    | .working n => (⟨joinOrDone 0 n, s.outcome.retain result⟩, some (.work 0 result))
    | .joining j k =>
      match result with
      | .success => (⟨joinOrDone (j + 1) k, s.outcome⟩, some (.join (j + 1)))
      | why => (⟨s.cursor, s.outcome.retain why⟩, some (.joinPending (j + 1) why))
    | .done _ => (s, none)

def drive (s : State) : List Turn → State × List Event
  | [] => (s, [])
  | t :: ts =>
    let (next, e) := step s t
    let (out, es) := drive next ts
    (out, e.toList ++ es)

structure Choice where
  children : Nat
  admission : Nat → Status := fun _ => .success
  foreground : Status := .success
  atJoin : Nat → Option Status := fun _ => none

private def joinTurns (c : Choice) (lane : Nat) : Nat → List Turn
  | 0 => []
  | k + 1 =>
    let rest := .answer .success :: joinTurns c (lane + 1) k
    match c.atJoin lane with
    | some .failure => .answer .failure :: rest
    | some .cancel => .answer .cancel :: rest
    | _ => rest

private def startTurns (c : Choice) (n : Nat) : Nat → List Turn
  | 0 => .answer c.foreground :: joinTurns c 1 n
  | k + 1 =>
    match c.admission (n + 1) with
    | .success => .answer .success :: startTurns c (n + 1) k
    | why => .answer why :: joinTurns c 1 n

private def admissionTurns (c : Choice) (started : Nat) : Nat → List Turn
  | 0 => []
  | k + 1 =>
    match c.admission (started + 1) with
    | .success => .answer .success :: admissionTurns c (started + 1) k
    | why => [.answer why]

/-- A stage supplies replies only to its own operations. For example, a failed
    start jumps over foreground work and leaves the published prefix to join. -/
private def Stage.turns (stage : Stage) (c : Choice) (s : State) : List Turn :=
  match stage, s.cursor with
  | .startChildren, .spawning n k => admissionTurns c n (k + 1)
  | .foreground, .working _ => [.answer c.foreground]
  | .joinStarted, .joining j k => joinTurns c (j + 1) (k + 1)
  | _, _ => []

private def staged (c : Choice) (s : State) : List Stage → List Turn
  | [] => []
  | stage :: stages =>
    let ts := stage.turns c s
    ts ++ staged c (drive s ts).1 stages

def stageTurns (stages : List Stage) (c : Choice) : List Turn :=
  staged c (initial c.children) stages

def choices (c : Choice) := stageTurns control c
def actions (c : Choice) := (drive (initial c.children) (choices c)).2
def status (c : Choice) := (drive (initial c.children) (choices c)).1.outcome

@[simp] private theorem live_start (n k : Nat) (first : Status) :
    (State.mk (startOrWork n k) first).live = List.range' 1 n := by cases k <;> rfl

@[simp] private theorem live_drain (j k : Nat) (first : Status) :
    (State.mk (joinOrDone j k) first).live = List.range' (j + 1) k := by cases k <;> rfl

@[simp] theorem initial_live (n : Nat) : (initial n).live = [] := by simp [initial]

theorem run_append (live : List Nat) (xs ys : List Event) :
    run live (xs ++ ys) = (run live xs).bind (run · ys) := by
  induction xs generalizing live with
  | nil => rfl
  | cons e es ih => simp [run, ih, Option.bind_assoc]

/-- Each source turn changes the independent ledger by precisely the event it
    returned. No-response turns neither release nor reacquire a handle. -/
theorem step_ledger (s : State) (t : Turn) :
    run s.live (step s t).2.toList = some (step s t).1.live := by
  obtain ⟨cur, first⟩ := s
  cases t with
  | wait => rfl
  | answer result =>
    cases cur with
    | spawning n k =>
      cases result <;> simp only [step, live_start, live_drain] <;>
        simp [run, tick, State.live, List.range'_1_concat, Nat.add_comm]
    | working n =>
      simp only [step, live_drain]
      simp [run, tick, State.live]
    | joining j k =>
      cases result <;> simp only [step, live_drain] <;> simp [run, tick, State.live, List.range'_succ]
    | done j => rfl

/-- On every finite schedule the raw machine runs without fault and its ledger
    equals the not-yet-joined suffix of the admitted child IDs. -/
theorem drive_ledger (s : State) (ts : List Turn) :
    run s.live (drive s ts).2 = some (drive s ts).1.live := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simpa [drive, run_append, step_ledger] using ih (step s t).1

theorem conservation (s : State) : s.joined + s.live.length = s.started := by
  obtain ⟨cursor, _⟩ := s
  cases cursor <;> simp [State.joined, State.live, State.started]

theorem cleanup_ready (s : State) (done : s.mode = .done) :
    s.joined = s.started ∧ s.live = [] := by
  obtain ⟨cursor, _⟩ := s
  cases cursor <;> simp_all [State.mode, State.live, State.started, State.joined]

theorem retain_error (s : State) (ts : List Turn) (first : s.outcome ≠ .success) :
    (drive s ts).1.outcome = s.outcome := by
  have keep : ∀ (u : State) (t : Turn), u.outcome ≠ .success → (step u t).1.outcome = u.outcome := by
    rintro ⟨cursor, rc⟩ t rcBad
    cases t with
    | wait => rfl
    | answer result => cases rc <;> cases cursor <;> cases result <;> simp_all [step, Status.retain]
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    have first' := keep s t first
    exact (ih (step s t).1 (first' ▸ first)).trans first'

theorem mem_live (s : State) (i : Nat) :
    i ∈ s.live ↔ s.joined < i ∧ i ≤ s.started := by
  obtain ⟨cursor, _⟩ := s
  cases cursor <;> simp [State.live, State.joined, State.started] <;> omega

private def ceiling (s : State) : Nat :=
  match s.cursor with
  | .spawning n k => n + (k + 1)
  | _ => s.started

private theorem advance (s : State) (t : Turn) :
    s.joined ≤ (step s t).1.joined ∧ s.started ≤ (step s t).1.started ∧
      ceiling (step s t).1 ≤ ceiling s := by
  obtain ⟨cursor, rc⟩ := s
  cases t with
  | wait => simp [step]
  | answer reply =>
    cases cursor with
    | spawning n k =>
      cases reply <;> cases n <;> cases k <;> simp [step, startOrWork, joinOrDone,
        State.joined, State.started, ceiling] <;> omega
    | working n => cases n <;> simp [step, joinOrDone, State.joined, State.started, ceiling]
    | joining j k =>
      cases k <;> cases reply <;> simp [step, joinOrDone, State.joined, State.started, ceiling] <;> omega
    | done j => simp [step]

private theorem advances (s : State) (ts : List Turn) :
    s.joined ≤ (drive s ts).1.joined ∧ s.started ≤ (drive s ts).1.started ∧
      ceiling (drive s ts).1 ≤ ceiling s := by
  induction ts generalizing s with
  | nil => simp [drive]
  | cons t ts ih =>
    obtain ⟨j, n, c⟩ := advance s t
    obtain ⟨js, ns, cs⟩ := ih (step s t).1
    exact ⟨Nat.le_trans j js, Nat.le_trans n ns, Nat.le_trans cs c⟩

theorem started_le_requested (n : Nat) (ts : List Turn) : (drive (initial n) ts).1.started ≤ n := by
  have bounded (s : State) : s.started ≤ ceiling s := by
    obtain ⟨cursor, rc⟩ := s
    cases cursor <;> simp [ceiling, State.started]
  have initialBound : ceiling (initial n) = n := by
    cases n <;> simp [ceiling, initial, State.started, startOrWork]
  simpa only [initialBound] using Nat.le_trans (bounded _) (advances (initial n) ts).2.2

theorem retired_stays_retired (s : State) (ts : List Turn) (h : lane ≤ s.joined) :
    lane ∉ (drive s ts).1.live := by
  rw [mem_live]
  have later := (advances s ts).1
  omega

private theorem join_closed (c : Choice) (j k : Nat) (rc : Status) :
    (drive ⟨joinOrDone j k, rc⟩ (joinTurns c (j + 1) k)).1.mode = .done := by
  induction k generalizing j rc with
  | zero => rfl
  | succ k ih =>
    cases h : c.atJoin (j + 1) with
    | none => simpa only [joinTurns, h, joinOrDone, drive, step] using ih (j + 1) rc
    | some why =>
      cases why <;> simp only [joinTurns, h, joinOrDone, drive, step] <;> exact ih (j + 1) _

private theorem start_closed (c : Choice) (n k : Nat) (rc : Status) :
    (drive ⟨startOrWork n k, rc⟩ (startTurns c n k)).1.mode = .done := by
  induction k generalizing n rc with
  | zero => exact join_closed c 0 n (rc.retain c.foreground)
  | succ k ih =>
    cases h : c.admission (n + 1) <;> simp only [startTurns, h, startOrWork, drive, step]
    · exact ih (n + 1) rc
    · exact join_closed c 0 n _
    · exact join_closed c 0 n _

private theorem join_stage (c : Choice) (j k : Nat) (rc : Status) :
    staged c ⟨joinOrDone j k, rc⟩ [.joinStarted] = joinTurns c (j + 1) k := by
  cases k <;> simp [staged, Stage.turns, joinOrDone, joinTurns]

private theorem skipped_foreground (c : Choice) (n : Nat) (rc : Status) :
    staged c ⟨joinOrDone 0 n, rc⟩ [.foreground, .joinStarted] = joinTurns c 1 n := by
  cases n <;> simp [staged, Stage.turns, joinOrDone, drive, joinTurns]

private theorem foreground_stage (c : Choice) (n : Nat) (rc : Status) :
    staged c ⟨.working n, rc⟩ [.foreground, .joinStarted] =
      .answer c.foreground :: joinTurns c 1 n := by
  change [.answer c.foreground] ++ staged c ⟨joinOrDone 0 n, rc.retain c.foreground⟩ [.joinStarted] = _
  rw [join_stage]
  rfl

private theorem admission_then_tail (c : Choice) (n k : Nat) (rc : Status) :
    admissionTurns c n k ++
      staged c (drive ⟨startOrWork n k, rc⟩ (admissionTurns c n k)).1
        [.foreground, .joinStarted] = startTurns c n k := by
  induction k generalizing n rc with
  | zero => exact foreground_stage c n rc
  | succ k ih =>
    cases h : c.admission (n + 1) with
    | success =>
      simpa [admissionTurns, startTurns, h, startOrWork, drive, step] using
        congrArg (List.cons (.answer .success)) (ih (n + 1) rc)
    | failure =>
      simpa [admissionTurns, startTurns, h, startOrWork, drive, step] using
        congrArg (List.cons (.answer .failure)) (skipped_foreground c n (rc.retain .failure))
    | cancel =>
      simpa [admissionTurns, startTurns, h, startOrWork, drive, step] using
        congrArg (List.cons (.answer .cancel)) (skipped_foreground c n (rc.retain .cancel))

private theorem control_turns (c : Choice) : choices c = startTurns c 0 c.children := by
  unfold choices stageTurns control staged
  have start : Stage.turns .startChildren c (initial c.children) = admissionTurns c 0 c.children := by
    cases c.children <;> rfl
  rw [start]
  exact admission_then_tail c 0 c.children .success

theorem closed (c : Choice) : (drive (initial c.children) (choices c)).1.mode = .done :=
  (control_turns c) ▸ start_closed c 0 c.children .success

theorem balanced (c : Choice) : run [] (actions c) = some [] := by
  simpa [actions, (cleanup_ready _ (closed c)).2] using drive_ledger (initial c.children) (choices c)

/-- If the remaining admissions and joins answer successfully, every finite
    prefix has a finite extension that permits returning the borrowed storage. -/
theorem can_finish (s : State) : ∃ turns, (drive s turns).1.mode = .done ∧ (drive s turns).1.live = [] := by
  let c : Choice := ⟨0, fun _ => .success, .success, fun _ => none⟩
  obtain ⟨cursor, rc⟩ := s
  suffices finish : ∃ ts, (drive ⟨cursor, rc⟩ ts).1.mode = .done by
    obtain ⟨ts, done⟩ := finish
    exact ⟨ts, done, (cleanup_ready _ done).2⟩
  cases cursor with
  | spawning n k => exact ⟨_, start_closed c n (k + 1) rc⟩
  | working n => exact ⟨_, start_closed c n 0 rc⟩
  | joining j k => exact ⟨_, join_closed c j (k + 1) rc⟩
  | done j => exact ⟨[], rfl⟩

namespace Examples

/-- Moving the join before admission leaves the new child using borrowed storage. -/
example : (drive (initial 1) (stageTurns [.joinStarted, .startChildren, .foreground]
    { children := 1 })).1.live = [1] := rfl

private def interrupted : Choice :=
  { children := 3, admission := fun i => if i = 2 then .failure else .success,
    atJoin := fun _ => some .cancel }

/-- Cancellation arrives during the join after a failed start. The first fault
    remains observable. The acknowledged join consumes the original handle. -/
example : (actions interrupted, status interrupted) =
    ([.start 1, .startStopped 2 .failure, .joinPending 1 .cancel, .join 1], .failure) := rfl

-- A failed start never published lane 2. Joining it faults on the raw ledger.
example : run [] [.start 1, .startStopped 2 .failure, .join 2] = none := rfl

-- A negative join receipt keeps the same debt; an early release would leave
-- this child with access to the host's freed image and scratch space.
example : (run [] [.start 1, .startStopped 2 .failure, .joinPending 1 .cancel]).map List.isEmpty
    = some false := rfl

end Examples

end Colang.HostWorker
