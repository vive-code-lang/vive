import Colang.HostLanguageCode

/-!
Worker-group replay through the erased instruction table. While the group
returns one closed command fragment to the host language, the ordinary
Language machine can execute its individual start, work, and join events.
-/
namespace Colang.HostLanguage
open HostWorker (Mode)
open Language (Machine)

def loopPC : Mode → Nat
  | .spawning => 1
  | .working => 2
  | .joining => 3
  | .done => 4

private abbrev Runs (closed : Host.Resource → Bool) (image : Image) (ts : List (Language.Turn Event))
    (a b : State) := Language.run (runtime closed) image a () ts = some (b, ())

private theorem Runs.refl (s : State) : Runs closed image [] s s := rfl

private theorem Runs.single (e : Language.Turn Event)
    (h : Language.step (runtime closed) image e a () = some (b, ())) :
    Runs closed image [e] a b := by simp [Runs, Language.run, h]

private theorem Runs.trans (p : Runs closed image xs a b) (q : Runs closed image ys b c) :
    Runs closed image (xs ++ ys) a c := by simpa [Runs, chain, p] using q

private def skipTurns (m n : Mode) := List.replicate (loopPC n - loopPC m) admin

private def turnSteps (m n : Mode) (t : HostWorker.Turn) : List (Language.Turn Event) :=
  if m = .done then [] else
    event t :: List.replicate (loopPC n - (loopPC m + 1)) admin

/-- Translate each environmental observation to one core instruction. Empty
    intermediate phases need only administrative turns to reach the next one. -/
def workerTurns (s : HostWorker.State) : List HostWorker.Turn → List (Language.Turn Event)
  | [] => []
  | t :: ts =>
    let next := (HostWorker.step s t).1
    turnSteps s.mode next.mode t ++ workerTurns next ts

def replayTurns (c : HostWorker.Choice) : List (Language.Turn Event) :=
  let s := HostWorker.initial c.children
  skipTurns .spawning s.mode ++ workerTurns s (HostWorker.choices c)

private theorem loop_dispatch {image : Image} {closed : Host.Resource → Bool} {live : List Host.Resource}
    {i next : Nat} (proc : image[i]? = some (code (workerProc live next)))
    (mode : Mode) (active : mode ≠ .done) (x y : Data) (w : HostWorker.Turn) (b : Bool)
    (moved : stepWorker mode x w = some (.next b y ())) :
    Runs closed image [event w] (.active i (loopPC mode) x)
      (.active i (if b then loopPC mode else loopPC mode + 1) y) := by
  apply Runs.single (event w)
  have spawn : (code (workerProc live next))[1]? = some (.prim .spawn 1 2) := rfl
  have work : (code (workerProc live next))[2]? = some (.prim .work 2 3) := rfl
  have join : (code (workerProc live next))[3]? = some (.prim .join 3 4) := rfl
  cases mode <;> cases b <;> simp_all [Language.step, Language.fetch, Language.dispatch,
    loopPC, spawn, work, join, runtime, effect, event, Language.pick]

private theorem seek {image : Image} {closed : Host.Resource → Bool} {live : List Host.Resource}
    {i next : Nat} (proc : image[i]? = some (code (workerProc live next)))
    (m : Mode) (x : Data) (le : loopPC m ≤ loopPC x.worker.mode) :
    Runs closed image (skipTurns m x.worker.mode) (.active i (loopPC m) x) (.active i (loopPC x.worker.mode) x) := by
  have skip (u : Mode) (loop : u ≠ .done) (other : x.worker.mode ≠ u) :
      Runs closed image [admin] (.active i (loopPC u) x) (.active i (loopPC u + 1) x) :=
    loop_dispatch proc u loop x x .wait false (by simp [stepWorker, other])
  have a (h : x.worker.mode ≠ .spawning) := skip .spawning (by decide) h
  have b (h : x.worker.mode ≠ .working) := skip .working (by decide) h
  have c (h : x.worker.mode ≠ .joining) := skip .joining (by decide) h
  cases m <;> cases q : x.worker.mode <;> simp [q, loopPC, skipTurns] at le ⊢
  all_goals first
    | exact Runs.refl _
    | exact a (by simp [q])
    | exact b (by simp [q])
    | exact c (by simp [q])
    | exact (a (by simp [q])).trans (b (by simp [q]))
    | exact (b (by simp [q])).trans (c (by simp [q]))
    | exact (a (by simp [q])).trans ((b (by simp [q])).trans (c (by simp [q])))

private def nextMode : Mode → Mode
  | .spawning => .working
  | .working => .joining
  | .joining | .done => .done

private theorem next_pc (m : Mode) (active : m ≠ .done) : loopPC (nextMode m) = loopPC m + 1 := by
  cases m <;> simp_all [nextMode, loopPC]

theorem forward (s : HostWorker.State) (t : HostWorker.Turn) :
    loopPC s.mode ≤ loopPC (HostWorker.step s t).1.mode := by
  obtain ⟨cursor, rc⟩ := s
  cases t with
  | wait => exact Nat.le_refl _
  | answer reply =>
    cases cursor with
    | spawning n k => cases n <;> cases k <;> cases reply <;> exact of_decide_eq_true rfl
    | working n => cases n <;> cases reply <;> exact of_decide_eq_true rfl
    | joining j k => cases k <;> cases reply <;> exact of_decide_eq_true rfl
    | done j => exact Nat.le_refl _

theorem strict {p q : Mode} (le : loopPC p ≤ loopPC q) (ne : q ≠ p) :
    loopPC p + 1 ≤ loopPC q := by cases p <;> cases q <;> simp_all [loopPC]

private theorem completed_step (s : HostWorker.State) (t : HostWorker.Turn) (done : s.mode = .done) :
    HostWorker.step s t = (s, none) := by
  obtain ⟨cur, rc⟩ := s
  cases cur <;> cases t <;> simp_all [HostWorker.State.mode, HostWorker.step]

/-- Materialize a checked worker prefix in the host state and its event log. -/
def withWorkerEvents (x : Data) (s : HostWorker.State) (es : List HostWorker.Event) : Data :=
  {x with machine := {x.machine with pending := s.live}, worker := s, log := x.log ++ es.map Host.Action.worker}

private theorem observed_empty (x : Data) (h : x.machine.pending = x.worker.live) :
    withWorkerEvents x x.worker [] = x := by simp [withWorkerEvents, ← h]

private theorem observed_append (x : Data) (s t : HostWorker.State) (es fs : List HostWorker.Event) :
    withWorkerEvents (withWorkerEvents x s es) t fs = withWorkerEvents x t (es ++ fs) := by
  simp [withWorkerEvents, List.append_assoc]

private theorem simulate_turn {image : Image} {closed : Host.Resource → Bool} {live : List Host.Resource}
    {i next : Nat} (proc : image[i]? = some (code (workerProc live next)))
    (x : Data) (t : HostWorker.Turn) (backing : Host.usable Host.borrowed x.machine.live = true)
    (pending : x.machine.pending = x.worker.live) :
    let (s, obs) := HostWorker.step x.worker t
    Runs closed image (turnSteps x.worker.mode s.mode t) (.active i (loopPC x.worker.mode) x)
      (.active i (loopPC s.mode) (withWorkerEvents x s obs.toList)) := by
  cases he : HostWorker.step x.worker t with
  | mk s obs =>
    by_cases done : x.worker.mode = .done
    · rw [completed_step x.worker t done] at he
      cases he
      simpa [turnSteps, done, observed_empty x pending] using
        Runs.refl (closed := closed) (image := image) (.active i (loopPC x.worker.mode) x)
    have safe : HostWorker.run x.machine.pending obs.toList = some s.live := by
      simpa [he, pending] using HostWorker.step_ledger x.worker t
    have rt := Host.worker_exec x.machine obs.toList s.live backing safe
    have ef : stepWorker x.worker.mode x t =
        some (.next (decide (s.mode = x.worker.mode)) (withWorkerEvents x s obs.toList) ()) := by
      simp [stepWorker, he, emit, rt, withWorkerEvents]
    have move := loop_dispatch (closed := closed) proc x.worker.mode done x _ t _ ef
    by_cases stays : s.mode = x.worker.mode
    · have noSkips : loopPC x.worker.mode - (loopPC x.worker.mode + 1) = 0 := by omega
      simpa [turnSteps, done, stays, noSkips] using move
    have up : loopPC x.worker.mode ≤ loopPC s.mode := by simpa [he] using forward x.worker t
    have onward : loopPC (nextMode x.worker.mode) ≤ loopPC s.mode := by
      rw [next_pc _ done]
      exact strict up stays
    have rest := seek (closed := closed) proc (nextMode x.worker.mode) (withWorkerEvents x s obs.toList) onward
    simp only [skipTurns, next_pc _ done] at rest
    simp only [stays, decide_false, Bool.false_eq_true, ↓reduceIte] at move
    simpa [turnSteps, done] using move.trans rest

/-- Run the generated core turns for any finite sequence of observations,
    including a prefix that leaves some joins pending. -/
theorem worker_prefix {image : Image} {closed : Host.Resource → Bool} {live : List Host.Resource}
    {i next : Nat} (proc : image[i]? = some (code (workerProc live next)))
    (x : Data) (ts : List HostWorker.Turn) (backing : Host.usable Host.borrowed x.machine.live = true)
    (pending : x.machine.pending = x.worker.live) :
    let (s, es) := HostWorker.drive x.worker ts
    Language.run (runtime closed) image (.active i (loopPC x.worker.mode) x) () (workerTurns x.worker ts) =
      some (.active i (loopPC s.mode) (withWorkerEvents x s es), ()) := by
  induction ts generalizing x with
  | nil => simpa [Runs, workerTurns, HostWorker.drive, observed_empty x pending] using
      Runs.refl (closed := closed) (image := image) (.active i (loopPC x.worker.mode) x)
  | cons t ts ih =>
    generalize hp : HostWorker.step x.worker t = first
    obtain ⟨s, obs⟩ := first
    have move := simulate_turn (closed := closed) proc x t backing pending
    simp only [hp] at move
    let y := withWorkerEvents x s obs.toList
    have rest := ih y backing rfl
    generalize hd : HostWorker.drive s ts = result
    obtain ⟨q, es⟩ := result
    change (match HostWorker.drive s ts with
      | (q, es) => Runs closed image (workerTurns s ts) (.active i (loopPC s.mode) y)
          (.active i (loopPC q.mode) (withWorkerEvents y q es))) at rest
    simp only [hd] at rest
    simpa only [Runs, workerTurns, HostWorker.drive, hp, hd, y, observed_append] using move.trans rest

/-- Execute the start, foreground and join blocks of the compiled procedure.
    Every worker event in the host log comes from the same individual turn as
    in the ownership ledger. PC 4 is the point before the final host poll. -/
theorem replayTurns_run (cg : HostWorker.Choice) (x : Data) (i next : Nat) (live : List Host.Resource)
    (closed : Host.Resource → Bool) (image : Image) (proc : image[i]? = some (code (workerProc live next)))
    (backing : Host.usable Host.borrowed x.machine.live = true) (empty : x.machine.pending = []) :
    Language.run (runtime closed) image (.active i 1 { x with worker := HostWorker.initial cg.children })
        () (replayTurns cg) = some (.active i 4 {x with
          worker := (HostWorker.drive (HostWorker.initial cg.children) (HostWorker.choices cg)).1,
          log := x.log ++ (HostWorker.actions cg).map Host.Action.worker}, ()) ∧
      Host.exec x.machine ((HostWorker.actions cg).map Host.Action.worker) = some x.machine := by
  let start := { x with worker := HostWorker.initial cg.children }
  have bound : loopPC .spawning ≤ loopPC start.worker.mode := by cases start.worker.mode <;> decide
  have begin := seek (closed := closed) proc .spawning start bound
  have replay := worker_prefix (closed := closed) proc start (HostWorker.choices cg) backing
    (by simpa [start] using empty)
  have complete := HostWorker.closed cg
  have quiet := (HostWorker.cleanup_ready _ complete).2
  change (HostWorker.drive start.worker (HostWorker.choices cg)).1.mode = .done at complete
  change (HostWorker.drive start.worker (HostWorker.choices cg)).1.live = [] at quiet
  have whole : Runs closed image (replayTurns cg) (.active i 1 start)
      (.active i 4 {x with
        worker := (HostWorker.drive start.worker (HostWorker.choices cg)).1,
        log := x.log ++ (HostWorker.actions cg).map Host.Action.worker}) := by
    cases h : HostWorker.drive start.worker (HostWorker.choices cg) with
    | mk finish es =>
      have mode : finish.mode = .done := by simpa only [h] using complete
      have emptyAtEnd : finish.live = [] := by simpa only [h] using quiet
      have log : HostWorker.actions cg = es := by simpa only [HostWorker.actions] using congrArg Prod.snd h
      simp only [h] at replay
      simpa [replayTurns, skipTurns, h, mode, loopPC, withWorkerEvents, start, emptyAtEnd, ← empty, log]
        using begin.trans (ys := workerTurns start.worker (HostWorker.choices cg)) replay
  refine ⟨whole, ?_⟩
  simpa [← empty] using Host.worker_exec x.machine (HostWorker.actions cg) [] backing
    (by simpa [empty] using HostWorker.balanced cg)

theorem worker_replay (cg : HostWorker.Choice) (x : Data) (i next : Nat) (live : List Host.Resource)
    (closed : Host.Resource → Bool) (image : Image) (proc : image[i]? = some (code (workerProc live next)))
    (backing : Host.usable Host.borrowed x.machine.live = true) (empty : x.machine.pending = []) :
    ∃ turns, Language.run (runtime closed) image (.active i 1 { x with worker := HostWorker.initial cg.children })
        () turns = some (.active i 4 {x with
          worker := (HostWorker.drive (HostWorker.initial cg.children) (HostWorker.choices cg)).1,
          log := x.log ++ (HostWorker.actions cg).map Host.Action.worker}, ()) ∧
      Host.exec x.machine ((HostWorker.actions cg).map Host.Action.worker) = some x.machine := by
  exact ⟨replayTurns cg, replayTurns_run cg x i next live closed image proc backing empty⟩

end Colang.HostLanguage
