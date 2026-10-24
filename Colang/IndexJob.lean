import Colang.Callback
import Colang.Pipeline

/-!
The job token carries an immutable byte array and permission to fill a finite
output array. A task's consuming instruction invokes the entire index loop in
one scheduler step. The snapshot of the loop's word store is the observable
image of this buffer. Cancellation can interleave at the job boundary.
-/
namespace Colang.IndexJob

open Colang.Concurrent (World Event)
open Colang.Pipeline (Loop Status Report Index Words)

structure Job where
  input : Array UInt8
  capacity : Nat

def admits (j : Job) (out : Array Nat) : Bool := decide (j.capacity ≤ out.size)

structure Notice where
  status : Status
  stop : Nat
  written : Nat
  deriving DecidableEq, Repr

def Notice.ofReport (t : Report) : Notice := ⟨t.status, t.stop, t.headers.length⟩

structure State where
  workers : World Unit
  out : Array Nat
  notices : List Notice := []

private def readWords (a : Array Nat) : Words := fun i => a[i]?.getD 0
private def snapshot (length : Nat) (w : Words) : Array Nat := .ofFn fun i : Fin length => w i

/-- The raw worker executes the same erased Loop.run used by the native probe.
    A raw unbound register or timeout is a fault (none) at the service boundary. -/
def step (loop : Loop) (j : Job) (s : State) (e : Event Unit) : Option State := do
  let w ← (Concurrent.tick s.workers e).toOption
  if Callback.action s.workers e = .invoke then
    let .returned r := Pipeline.runJob loop j.input j.capacity (readWords s.out) | none
    return ⟨w, snapshot s.out.size r.words, ⟨r.status, r.offset, r.written⟩ :: s.notices⟩
  else
    return {s with workers := w}

def run (loop : Loop) (j : Job) (s : State) : List (Event Unit) → Option State
  | [] => some s
  | e :: rest => do run loop j (← step loop j s e) rest

private def Retired (w : World Unit) := () ∈ w.bags .cleanup ∨ () ∈ w.bags .finished

private theorem cannot_invoke (valid : Concurrent.Valid (fun _ : Unit => true) w)
    (past : Retired w) (tick : Concurrent.tick w e = .ok w') : Callback.action w e ≠ .invoke := by
  intro called
  obtain ⟨⟨a, held⟩, _⟩ := Callback.invoke_origin called tick
  rcases past with pending | finished
  · have := Concurrent.exclusive valid held pending; contradiction
  · have := Concurrent.exclusive valid held finished; contradiction

/-- Recovery, disposal, repeated completion notifications and other runnable
    tasks cannot call an already retired job. This applies to arbitrary raw loops. -/
theorem retired_preserves (valid : Concurrent.Valid (fun _ : Unit => true) s.workers)
    (past : Retired s.workers) (loop : Loop) (j : Job) (events : List (Event Unit)) :
    ∃ t, run loop j s events = some t ∧ t.out = s.out ∧ t.notices = s.notices := by
  induction events generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨w, tick, hw⟩ := Callback.tick_ok valid e
    have idle := cannot_invoke valid past tick
    let next := {s with workers := w}
    obtain ⟨t, rest, out, reports⟩ := ih (s := next) hw (Concurrent.terminal_stays_terminal past tick)
    exact ⟨t, by simpa [run, step, tick, idle, next, Except.toOption] using rest, out, reports⟩

/-- A cancelled task can reclaim its own job. A closed mailbox reclaims the job
    while it is queued there. After receive, the worker owns cancellation. -/
inductive Abandons (w : World Unit) : Event Unit → Prop where
  | task : () ∈ w.bags (.task a) → Abandons w (.cancelTask a)
  | mailbox : () ∈ w.bags (.mailbox q) → Abandons w (.closeMailbox q)

theorem cancellation_preserves (valid : Concurrent.Valid (fun _ : Unit => true) s.workers)
    (abort : Abandons s.workers e) (loop : Loop) (j : Job) (later : List (Event Unit)) :
    ∃ t, run loop j s (e :: later) = some t ∧ t.out = s.out ∧ t.notices = s.notices := by
  obtain ⟨w, tick, hw⟩ := Callback.tick_ok valid e
  have pending : () ∈ w.bags .cleanup := by
    cases abort with
    | task held | mailbox held =>
      simp only [Concurrent.tick] at tick
      cases tick
      exact List.mem_append_left _ held
  have idle : Callback.action s.workers e ≠ .invoke := by cases abort <;> simp [Callback.action]
  let next := {s with workers := w}
  obtain ⟨t, rest, out, reports⟩ := retired_preserves (s := next) hw (.inl pending) loop j later
  exact ⟨t, by simpa [run, step, tick, idle, next, Except.toOption] using rest, out, reports⟩

private inductive Progress (body : Scan.Fields 1) (j : Job) (prior : Array Nat) (s : State) : Prop where
  | waiting : s.out = prior → s.notices = [] → Progress body j prior s
  | indexed (t : Report) : Index body j.input 0 j.capacity t →
    s.out = snapshot prior.size (Pipeline.place (readWords prior) 0 t.headers) →
    s.notices = [Notice.ofReport t] → Retired s.workers → Progress body j prior s

private theorem run_sound {s : State} (body : Scan.Fields 1) (j : Job) (prior : Array Nat)
    (valid : Concurrent.Valid (fun _ : Unit => true) s.workers) (phase : Progress body j prior s)
    (events : List (Event Unit)) :
    ∃ t, run (Pipeline.lower body) j s events = some t ∧
      Concurrent.Valid (fun _ : Unit => true) t.workers ∧ Progress body j prior t := by
  induction events generalizing s with
  | nil => exact ⟨s, rfl, valid, phase⟩
  | cons e es ih =>
    obtain ⟨w, tick, hw⟩ := Callback.tick_ok valid e
    by_cases call : Callback.action s.workers e = .invoke
    · cases phase with
      | waiting out empty =>
        obtain ⟨r, spec, invoked⟩ := Pipeline.job_refines body j.input j.capacity (readWords s.out)
        let next : State := ⟨w, snapshot s.out.size (Pipeline.place (readWords s.out) 0 r.headers),
          [Notice.ofReport r]⟩
        obtain ⟨t, ran, safe⟩ := ih (s := next) hw
          (.indexed r spec (by simp [next, out]) rfl (.inl (Callback.invoke_origin call tick).2))
        exact ⟨t, by simpa [run, step, tick, call, invoked, empty, next, Notice.ofReport, Except.toOption]
          using ran, safe⟩
      | indexed _ _ _ _ retired => exact False.elim (cannot_invoke valid retired tick call)
    · let next := {s with workers := w}
      have ph : Progress body j prior next := by
        cases phase with
        | waiting out none => exact .waiting out none
        | indexed r h out logged past =>
          exact .indexed r h out logged (Concurrent.terminal_stays_terminal past tick)
      obtain ⟨t, ran, safe⟩ := ih hw ph
      exact ⟨t, by simpa [run, step, tick, call, next, Except.toOption] using ran, safe⟩

/-- The caller can compare the finite output array with the source headers at
    every index. This includes the complete untouched suffix. -/
structure Result (t : Report) (before after : Array Nat) : Prop where
  size : after.size = before.size
  prefixWord (i : Nat) (h : i < t.headers.length) : after[i]? = some t.headers[i]
  suffixWord (i : Nat) (h : t.headers.length ≤ i) : after[i]? = before[i]?

private theorem snapshot_result (t : Report) (prior : Array Nat) (bounded : t.headers.length ≤ prior.size) :
    Result t prior (snapshot prior.size (Pipeline.place (readWords prior) 0 t.headers)) := by
  refine ⟨by simp [snapshot], ?_, ?_⟩
  · intro i hi
    have bound : i < prior.size := Nat.lt_of_lt_of_le hi bounded
    simp [snapshot, Array.getElem?_eq_getElem, bound]
    simpa using Pipeline.place_prefix (readWords prior) 0 t.headers i hi
  · intro i outside
    by_cases bound : i < prior.size
    · simp [snapshot, Array.getElem?_eq_getElem, bound, readWords,
        Pipeline.place_frame (readWords prior) 0 t.headers (Or.inr (by simpa using outside))]
    · simp [snapshot, Array.getElem?_eq_none, Nat.le_of_not_lt bound]

/-- Every accepted finite schedule runs without a fault. Every emitted notice
    names the actual typed index and each prefix word. The log counts invocations,
    so a hypothetical second successful call would violate the theorem. -/
theorem checked_schedules (body : Scan.Fields 1) (j : Job) (before : Array Nat)
    (cap : admits j before = true) (valid : Concurrent.Valid (fun _ : Unit => true) w)
    (events : List (Event Unit)) :
    ∃ t, run (Pipeline.lower body) j ⟨w, before, []⟩ events = some t ∧
      Concurrent.Valid (fun _ : Unit => true) t.workers ∧ t.notices.length ≤ 1 ∧
      (t.notices = [] → t.out = before) ∧
      ∀ n ∈ t.notices, ∃ report, Index body j.input 0 j.capacity report ∧
        n = Notice.ofReport report ∧ Result report before t.out := by
  obtain ⟨t, ran, hw, phase⟩ := run_sound (s := ⟨w, before, []⟩) body j before valid (.waiting rfl rfl) events
  refine ⟨t, ran, hw, ?_⟩
  cases phase with
  | waiting out empty => simp [empty, out]
  | indexed r spec out notice _ =>
    have bound : r.headers.length ≤ before.size := Nat.le_trans spec.bounds.1 (of_decide_eq_true cap)
    simp only [notice, List.length_cons, List.length_nil, Nat.zero_add, Nat.le_refl, List.cons_ne_nil,
      false_implies, List.mem_singleton, true_and]
    intro n hn
    exact ⟨r, spec, hn, out ▸ snapshot_result r before bound⟩

/-- When the adapter presents admitted LP64 loans, the exact index observed in
    the scheduled finite buffer also has authorized byte accesses, including
    offsets and completion metadata. -/
theorem granted_notice (body : Scan.Fields 1) (bytes : Array UInt8) (before : Array Nat)
    (args : IndexGrants.Args) (grants : IndexGrants.check sizes issued args = true)
    (backed : bytes.size = args.len) (capacity : args.cap ≤ before.size)
    (valid : Concurrent.Valid (fun _ : Unit => true) w) (events : List (Event Unit))
    (ran : run (Pipeline.lower body) ⟨bytes, args.cap⟩ ⟨w, before, []⟩ events = some t)
    (reported : n ∈ t.notices) :
    ∃ r, n = Notice.ofReport r ∧ Result r before t.out ∧ Pipeline.AccessSafe sizes issued args bytes r := by
  obtain ⟨s, same, _, _, _, logged⟩ :=
    checked_schedules body ⟨bytes, args.cap⟩ before (by simpa [admits] using capacity) valid events
  rw [ran] at same
  cases same
  obtain ⟨r, spec, met, stored⟩ := logged n reported
  obtain ⟨r', spec', _, accesses⟩ := Pipeline.job_safe grants body bytes backed (readWords before)
  exact ⟨r, met, stored, spec.deterministic spec' ▸ accesses⟩

namespace Examples

private def input : Array UInt8 := #[2, 11, 12, 0, 1, 99, 3, 42]
private def buffer : Array Nat := #[88, 89, 90, 91]
private def observe (job : Job) (out : Array Nat) (events : List (Event Unit)) :=
  (run (Pipeline.lower Scan.framedBytes) job ⟨Concurrent.Example.handoff, out, []⟩ events).map
    fun s => (s.notices, s.out)

private def invoke : List (Event Unit) := [.run 0, .run 1, .run 1]
example : observe ⟨input, 4⟩ buffer invoke =
    some ([⟨.malformed, 6, 3⟩], #[0, 3, 4, 91]) := by decide
example : observe ⟨input, 1⟩ buffer invoke =
    some ([⟨.full, 3, 1⟩], #[0, 89, 90, 91]) := by decide

-- Queue shutdown while enqueued and worker cancellation after receive preserve
-- every original word. A shutdown after receive still lets the worker index.
example : observe ⟨input, 4⟩ buffer [.run 0, .closeMailbox 5, .run 1, .completeCleanup ()] =
    some ([], buffer) := by decide
example : observe ⟨input, 4⟩ buffer [.run 0, .run 1, .cancelTask 1, .run 1, .completeCleanup ()] =
    some ([], buffer) := by decide
example : observe ⟨input, 4⟩ buffer [.run 0, .run 1, .closeMailbox 5, .run 1] =
    some ([⟨.malformed, 6, 3⟩], #[0, 3, 4, 91]) := by decide

-- With a falsely advertised capacity the raw worker announces three headers in
-- a one-word buffer. The caller must check physical capacity before submission.
private def oversized : Job := ⟨#[0, 0, 0], 3⟩
example : admits oversized #[99] = false ∧
    observe oversized #[99] invoke = some ([⟨.complete, 3, 3⟩], #[0]) := by decide

end Examples
end Colang.IndexJob
