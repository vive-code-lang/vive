import Vive.Builder

/-! Ownership semantics for a movable element of any layout. The underlying
cells, store/publish transfer and cleanup steps come from `Builder`. This
models element custody; it does not verify a native allocator or C lowering. -/
namespace Vive.OwnedStorage
open Builder

/-- Only the initialized prefix owns elements. We list it from the last
occupied slot to the first, the order in which pop and cleanup take them. -/
structure Prefix (α : Type) where
  bank : Raw α
  live : List α
  initialized : Ready bank live.length live

def Prefix.empty (capacity : Nat) : Prefix α :=
  ⟨⟨capacity, fun _ => none, none, .ready 0⟩, [], ⟨rfl, Nat.zero_le _, rfl⟩⟩

/-- A projection can report several independently owned fields of one record. -/
def Prefix.held (s : Prefix α) (owners : α → List τ) : List τ :=
  s.live.flatMap owners

private def Prefix.withCapacity (s : Prefix α) (n : Nat) (fits : s.live.length ≤ n) :
    Prefix α :=
  ⟨{ s.bank with capacity := n }, s.live,
    ⟨s.initialized.cursor, fits, s.initialized.prefixInit⟩⟩

private def Prefix.insert (s : Prefix α) (x : α) (room : s.live.length < s.bank.capacity) :
    Prefix α :=
  ⟨((s.bank.stage x).store x).publish, x :: s.live,
    (push_cuts s.bank x s.initialized room).2.2⟩

inductive PushResult (α : Type) where
  | moved (after : Prefix α)
  | refused (unchanged : Prefix α) (input : α)

/-- Consult the allocator's offered capacity only when full. A failed or
insufficient allocation leaves both the old prefix and the input with the caller. -/
def Prefix.push (s : Prefix α) (x : α) (offer : Option Nat) : PushResult α :=
  if h : s.live.length < s.bank.capacity then .moved (s.insert x h)
  else match offer with
    | some n =>
      if fits : s.live.length < n then
        .moved ((s.withCapacity n (Nat.le_of_lt fits)).insert x fits)
      else .refused s x
    | none => .refused s x

/-- Success publishes exactly one new record; refusal returns the identical
bank and record, even if a record holds several owners. -/
theorem push_result (s : Prefix α) (x : α) (offer : Option Nat) :
    match s.push x offer with
    | .moved after => after.live = x :: s.live
    | .refused old input => old = s ∧ input = x := by
  by_cases room : s.live.length < s.bank.capacity
  · simp [Prefix.push, room, Prefix.insert]
  · cases offer with
    | none => simp [Prefix.push, room]
    | some n =>
      by_cases fits : s.live.length < n <;>
        simp [Prefix.push, room, fits, Prefix.insert, Prefix.withCapacity]

theorem push_moves_iff (s : Prefix α) (x : α) (offer : Option Nat) :
    (∃ after, s.push x offer = .moved after) ↔
      s.live.length < s.bank.capacity ∨ ∃ n, offer = some n ∧ s.live.length < n := by
  by_cases room : s.live.length < s.bank.capacity
  · simp [Prefix.push, room]
  · cases offer with
    | none => simp [Prefix.push, room]
    | some n =>
      by_cases fits : s.live.length < n <;> simp [Prefix.push, room, fits]

def PushResult.held (r : PushResult α) (owners : α → List τ) : List τ :=
  match r with
  | .moved s => s.held owners
  | .refused s x => owners x ++ s.held owners

theorem push_conserves (owners : α → List τ) (s : Prefix α) (x : α) (offer : Option Nat) :
    (s.push x offer).held owners = owners x ++ s.held owners := by
  have h := push_result s x offer
  cases step : s.push x offer with
  | moved after =>
    rw [step] at h
    simp [PushResult.held, Prefix.held, h]
  | refused old input =>
    rw [step] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

private theorem last_cell (ok : Ready bank (n+1) (x :: xs)) :
    bank.cells n = some x ∧ readPrefix bank.cells n = some xs := by
  have h := ok.prefixInit
  cases cell : bank.cells n <;> cases tail : readPrefix bank.cells n <;>
    simp_all [readPrefix]

/-- Leave the bits in the old cell untouched. Decrementing the cursor makes
the returned record the sole owner of those fields. -/
def Prefix.pop : Prefix α → Prefix α × Option α
  | s@⟨_, [], _⟩ => (s, none)
  | ⟨bank, x :: xs, ok⟩ =>
    let tail : Prefix α := ⟨{ bank with cursor := .ready xs.length }, xs,
      ⟨rfl, Nat.le_of_succ_le ok.fits, (last_cell ok).2⟩⟩
    (tail, some x)

theorem pop_reads_last (s : Prefix α) :
    s.bank.pop? = s.pop.2.map (fun x => (x, s.pop.1.bank)) := by
  rcases s with ⟨bank, _ | ⟨x, xs⟩, ok⟩
  · simp [Prefix.pop, Raw.pop?, ok.cursor]
  · simp [Prefix.pop, Raw.pop?, ok.cursor, (last_cell ok).1]

/-- Pop transfers all owners of the last record, and no others. -/
theorem pop_conserves (owners : α → List τ) (s : Prefix α) :
    s.pop.2.toList.flatMap owners ++ s.pop.1.held owners = s.held owners := by
  rcases s with ⟨bank, _ | ⟨x, xs⟩, ok⟩ <;> simp [Prefix.pop, Prefix.held]

private theorem remaining (s : Prefix α) : s.bank.remaining = some s.live := by
  simp [Raw.remaining, s.initialized.cursor, s.initialized.prefixInit]

/-- Whether interrupted or uninterrupted, a completed disposal settles
exactly the tokens still held by the vector, in element and field order. -/
theorem dispose_exact (owners : α → List τ) (s : Prefix α) (events : List Event)
    (final_ : Cleanup α) (ran : (Cleanup.mk s.bank none []).run events = some final_)
    (empty : final_.buf.remaining = some []) (done_ : final_.inFlight = none) :
    final_.receipts.reverse.flatMap owners = s.held owners := by
  rw [completed_receipts s.live s.bank (remaining s) events final_ ran empty done_]
  rfl

/-- Every initialized prefix has a finite disposal schedule. -/
theorem can_dispose (s : Prefix α) :
    ∃ (events : List Event) (final_ : Cleanup α),
      (Cleanup.mk s.bank none []).run events = some final_ ∧
      final_.buf.remaining = some [] ∧ final_.inFlight = none := by
  obtain ⟨final_, ran, empty, done_⟩ :=
    drain_completes s.live (Cleanup.mk s.bank none []) rfl (remaining s)
  exact ⟨_, final_, ran, empty, done_⟩

/-- Popping transfers custody to the caller. Disposing the remaining storage
cannot also release the popped record, even though the old cell is intact. -/
theorem pop_then_dispose (owners : α → List τ) (s : Prefix α) (events : List Event)
    (final_ : Cleanup α) (ran : (Cleanup.mk s.pop.1.bank none []).run events = some final_)
    (empty : final_.buf.remaining = some []) (done_ : final_.inFlight = none) :
    s.pop.2.toList.flatMap owners ++ final_.receipts.reverse.flatMap owners = s.held owners := by
  rw [dispose_exact owners s.pop.1 events final_ ran empty done_]
  exact pop_conserves owners s

private def twoOwnerExample : Option (List Nat × List Nat) := do
  let owners := fun row : Nat × Nat => [row.1, row.2]
  let .moved first := (Prefix.empty 1).push (11, 12) none | none
  let .refused kept denied := first.push (21, 22) none | none
  let .moved vec := kept.push denied (some 2) | none
  let (tail, some popped) := vec.pop | none
  let final_ ← (Cleanup.mk tail.bank none []).run [.issue, .interrupt, .acknowledge]
  return (owners popped, final_.receipts.reverse.flatMap owners)

example : twoOwnerExample = some ([21, 22], [11, 12]) := by decide

end Vive.OwnedStorage
