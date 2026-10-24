import Std

namespace Colang.Builder

/-- One control value says how many slots own elements and whether the
    temporary owns another. The element bits in the temporary may outlive it. -/
inductive Cursor where
  | ready (used : Nat)
  | holding (used : Nat)
  deriving DecidableEq, Repr

def Cursor.used : Cursor → Nat
  | .ready n | .holding n => n

structure Raw (α : Type) where
  capacity : Nat
  cells : Nat → Option α
  temp : Option α
  cursor : Cursor

/-- The abstraction reads only the initialized prefix, in cleanup order. It
    fails if the cursor has published a slot which has never been written. -/
def readPrefix (cells : Nat → Option α) : Nat → Option (List α)
  | 0 => some []
  | n+1 => do return (← cells n) :: (← readPrefix cells n)

def Raw.remaining (r : Raw α) : Option (List α) := do
  match r.cursor with
  | .ready n => readPrefix r.cells n
  | .holding n => return (← r.temp) :: (← readPrefix r.cells n)

structure Ready (r : Raw α) (n : Nat) (xs : List α) : Prop where
  cursor : r.cursor = .ready n
  fits : n ≤ r.capacity
  prefixInit : readPrefix r.cells n = some xs

/-- The acquire/transfer returning to the builder installs this first owner. -/
def Raw.stage (r : Raw α) (x : α) : Raw α :=
  { r with temp := some x, cursor := .holding r.cursor.used }

def Raw.store (r : Raw α) (x : α) : Raw α :=
  { r with cells := fun i => if i = r.cursor.used then some x else r.cells i }

/-- A single control update transfers custody. Stale bits in the temporary
    are ignored by cleanup after publication. -/
def Raw.publish (r : Raw α) : Raw α := { r with cursor := .ready (r.cursor.used + 1) }

def push (r : Raw α) (x : α) : Raw α × Option α :=
  if r.cursor.used < r.capacity then (((r.stage x).store x).publish, none)
  else (r, some x)

private theorem untouched_prefix (cells : Nat → Option α) (i : Nat) (x : α) (n : Nat)
    (above : n ≤ i) :
    readPrefix (fun j => if j = i then some x else cells j) n = readPrefix cells n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [readPrefix, if_neg (show n ≠ i by omega), ih (by omega)]

/-- Cancellation before or after the physical slot store recovers every owner.
    On successful publication the same elements belong to the array, whose
    initialized prefix can serve as the precondition for the next push. -/
theorem push_cuts (r : Raw α) (x : α) (ok : Ready r n xs) (room : n < r.capacity) :
    (r.stage x).remaining = some (x :: xs) ∧
    ((r.stage x).store x).remaining = some (x :: xs) ∧
    Ready ((r.stage x).store x).publish (n+1) (x :: xs) := by
  have bound : n+1 ≤ r.capacity := by omega
  have pre := untouched_prefix r.cells n x n (Nat.le_refl _)
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩⟩
  all_goals simp [Raw.stage, Raw.store, Raw.publish, Raw.remaining, ok.cursor, Cursor.used,
    readPrefix, pre, ok.prefixInit, bound]

/-- A full destination gives back the input. New elements can be acquired even
    when a capacity limit is learned dynamically. -/
theorem push_refines (r : Raw α) (x : α) (ok : Ready r n xs) :
    if n < r.capacity then
      Ready (push r x).1 (n+1) (x :: xs) ∧ (push r x).2 = none
    else push r x = (r, some x) := by
  split <;> rename_i h
  · simpa [push, ok.cursor, Cursor.used, h] using (push_cuts r x ok h).2.2
  · simp [push, ok.cursor, Cursor.used, h]

/-- Pop a physical owner. Cleanup can migrate to a different task with just
    the backing store, cursor and owned temporary. -/
def Raw.pop? (r : Raw α) : Option (α × Raw α) := do
  match r.cursor with
  | .holding n => return (← r.temp, {r with cursor := .ready n})
  | .ready 0 => none
  | .ready (n+1) => return (← r.cells n, {r with cursor := .ready n})

private theorem pop_refines {r tail : Raw α} {x : α} (step : r.pop? = some (x, tail)) :
    r.remaining = tail.remaining.map (x :: ·) := by
  cases cur : r.cursor with
  | holding n =>
    cases elem : r.temp with
    | none => simp [Raw.pop?, cur, elem] at step
    | some y =>
      simp [Raw.pop?, cur, elem] at step
      obtain ⟨rfl, rfl⟩ := step
      cases h : readPrefix r.cells n <;> simp [Raw.remaining, cur, elem, h]
  | ready n =>
    cases n with
    | zero => simp [Raw.pop?, cur] at step
    | succ n =>
      cases elem : r.cells n with
      | none => simp [Raw.pop?, cur, elem] at step
      | some y =>
        simp [Raw.pop?, cur, elem] at step
        obtain ⟨rfl, rfl⟩ := step
        cases h : readPrefix r.cells n <;> simp [Raw.remaining, cur, readPrefix, elem, h]

structure Cleanup (α : Type) where
  buf : Raw α
  inFlight : Option α := none
  receipts : List α := []

inductive Event where
  | issue
  | acknowledge
  | interrupt
  deriving Repr

/-- A suspended cleanup retains custody of any issued release until its
    adapter reports terminal completion. Repeated interruptions preserve it. -/
def Cleanup.step (w : Cleanup α) : Event → Option (Cleanup α)
  | .interrupt => some w
  | .issue => do
    let none := w.inFlight | none
    let (x, tail) ← w.buf.pop?
    return { w with buf := tail, inFlight := some x }
  | .acknowledge => do
    let x ← w.inFlight
    return { w with inFlight := none, receipts := x :: w.receipts }

def Cleanup.account (w : Cleanup α) : Option (List α) :=
  w.buf.remaining.map fun xs => w.receipts.reverse ++ w.inFlight.toList ++ xs

theorem cleanup_step {w after : Cleanup α} {e : Event} (h : w.step e = some after) :
    after.account = w.account := by
  cases e with
  | interrupt => simpa [Cleanup.step] using congrArg (Option.map Cleanup.account) h.symm
  | issue =>
    cases hwait : w.inFlight with
    | some => simp [Cleanup.step, hwait] at h
    | none =>
      cases hp : w.buf.pop? with
      | none => simp [Cleanup.step, hwait, hp] at h
      | some pair =>
        obtain ⟨x, tail⟩ := pair
        simp [Cleanup.step, hwait, hp] at h
        subst after
        cases hr : tail.remaining <;> simp [Cleanup.account, pop_refines hp, hwait, hr]
  | acknowledge =>
    cases hwait : w.inFlight with
    | none => simp [Cleanup.step, hwait] at h
    | some x =>
      simp [Cleanup.step, hwait] at h
      subst after
      cases hr : w.buf.remaining <;> simp [Cleanup.account, hwait, hr]

def Cleanup.run (w : Cleanup α) : List Event → Option (Cleanup α)
  | [] => some w
  | e :: rest => do (← w.step e).run rest

theorem cleanup_trace (events : List Event) (w after : Cleanup α)
    (ran : w.run events = some after) : after.account = w.account := by
  induction events generalizing w with
  | nil => simpa [Cleanup.run] using congrArg (Option.map Cleanup.account) ran.symm
  | cons e rest ih =>
    cases hs : w.step e with
    | none => simp [Cleanup.run, hs] at ran
    | some u => exact (ih u (by simpa [Cleanup.run, hs] using ran)).trans (cleanup_step hs)

theorem completed_receipts (xs : List α) (b : Raw α) (initial : b.remaining = some xs)
    (events : List Event) (final_ : Cleanup α)
    (ran : (Cleanup.mk b none []).run events = some final_)
    (drained : final_.buf.remaining = some []) (done_ : final_.inFlight = none) :
    final_.receipts.reverse = xs := by
  simpa [Cleanup.account, drained, done_, initial] using cleanup_trace events _ _ ran

private theorem can_pop {r : Raw α} {x : α} {xs : List α}
    (owns : r.remaining = some (x :: xs)) :
    ∃ t, r.pop? = some (x, t) ∧ t.remaining = some xs := by
  cases hp : r.pop? with
  | none =>
    cases cur : r.cursor with
    | holding n =>
      cases h : r.temp <;> simp [Raw.remaining, Raw.pop?, cur, h] at owns hp
    | ready n =>
      cases n with
      | zero => simp [Raw.remaining, cur, readPrefix] at owns
      | succ n => cases h : r.cells n <;> simp [Raw.pop?, Raw.remaining, cur, readPrefix, h] at hp owns
  | some pair =>
    obtain ⟨v, t⟩ := pair
    have eq := (pop_refines hp).symm.trans owns
    cases hr : t.remaining <;> simp_all

private def drainEvents : List α → List Event
  | [] => []
  | _ :: rest => .issue :: .acknowledge :: drainEvents rest

/-- A finite initialized prefix admits a complete schedule whenever the
    adapter can acknowledge each issued release. -/
theorem drain_completes (xs : List α) (w : Cleanup α)
    (ready : w.inFlight = none) (initial : w.buf.remaining = some xs) :
    ∃ final_, w.run (drainEvents xs) = some final_ ∧
      final_.buf.remaining = some [] ∧ final_.inFlight = none := by
  induction xs generalizing w with
  | nil => exact ⟨w, rfl, initial, ready⟩
  | cons x xs ih =>
    obtain ⟨tail, hp, htail⟩ := can_pop initial
    obtain ⟨last, ran, done_⟩ := ih ⟨tail, none, x :: w.receipts⟩ rfl htail
    exact ⟨last, by simpa [drainEvents, Cleanup.run, Cleanup.step, ready, hp] using ran, done_⟩

/-- A library that consumes the temp before publishing the length loses 22
    if cleanup runs in between. Both physical slots still contain valid bits. -/
private def existing : Raw Nat :=
  { capacity := 3, cells := fun i => if i = 0 then some 11 else none,
    temp := none, cursor := .ready 1 }

private def saved := (existing.stage 22).store 22
private def lost := {saved with cursor := .ready 1}

example : saved.cells 1 = some 22 ∧ lost.remaining = some [11] := by decide
example : saved.remaining = some [22, 11] := by decide
example : ((Cleanup.mk saved none []).run
    [.issue, .interrupt, .acknowledge, .issue, .interrupt, .acknowledge]).map
    (fun s => s.receipts.reverse) = some [22, 11] := by decide

end Colang.Builder
