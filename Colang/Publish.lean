import Colang.Memory

/-!
One producer initializes stable payload cells once and publishes them through one
atomic flag. Its stores are sequenced on that thread. A flag read chooses an explicit
modification from that flag's history. Acquire imports the chosen store's release
frontier, the number of producer writes it orders. Each reader's flag observations
move forward. A plain read with an unordered conflicting write is a race fault.

This models the direct reads-from case of the C++ working draft
[atomics.order](https://eel.is/c++draft/atomics.order#2) and
[intro.races](https://eel.is/c++draft/intro.races). The release sequence used here
has one member. No RMW, fences, speculation, multiple producers, reclamation, or
eventual visibility. Correct native atomics, stable separate flag/payload storage,
exclusive initialization and the absence of subsequent payload mutation are assumed.
-/
namespace Colang.Publish

open Colang.Memory (Loan)

inductive StoreOrder where | relaxed | release
inductive LoadOrder where | relaxed | acquire

structure Message (bits : Nat) where
  word : BitVec bits
  releaseFront : Option Nat
  deriving Repr, DecidableEq

structure Raw (bits : Nat) where
  payloads : Array Nat
  flag : Array (Message bits)

structure Reader where
  flagFront : Nat := 0
  payloadFront : Nat := 0
  deriving Repr, DecidableEq

def Raw.empty (bits : Nat) : Raw bits := ⟨#[], #[⟨0, none⟩]⟩

def Raw.write (m : Raw bits) (v : Nat) : Raw bits :=
  {m with payloads := m.payloads.push v}

def Raw.store (m : Raw bits) (order : StoreOrder) (word : BitVec bits) : Raw bits :=
  let front := match order with | .relaxed => none | .release => some m.payloads.size
  {m with flag := m.flag.push ⟨word, front⟩}

/-- The scheduler chooses `rf`. The program observes only the loaded word. -/
def Raw.load (m : Raw bits) (order : LoadOrder) (r : Reader) (rf : Nat) :
    Option (BitVec bits × Reader) :=
  if r.flagFront ≤ rf then m.flag[rf]?.map fun msg =>
    let front := match order with
      | .relaxed => r.payloadFront
      | .acquire => max r.payloadFront (msg.releaseFront.getD 0)
    (msg.word, ⟨rf, front⟩)
  else none

inductive Fault where | missing | dataRace
  deriving Repr, DecidableEq

def Raw.plainRead (m : Raw bits) (r : Reader) (slot : Nat) : Except Fault Nat :=
  match m.payloads[slot]? with
  | none => .error .missing
  | some v => if slot < r.payloadFront then .ok v else .error .dataRace

/-- Litmus observation when the payload itself is atomic. The first load of this
cell may select its initial zero only if it has no ordered producer write. -/
inductive PayloadSource where | initial | written

def Raw.firstAtomicRead (m : Raw bits) (r : Reader) (slot : Nat) : PayloadSource → Option Nat
  | .initial => if r.payloadFront ≤ slot then some 0 else none
  | .written => m.payloads[slot]?

structure Ticket (bits : Nat) where
  slot : Nat
  fitsWord : slot + 1 < 2^bits

def Ticket.word (t : Ticket bits) := BitVec.ofNat bits (t.slot + 1)
def Ticket.loan (t : Ticket bits) : Loan := ⟨⟨0, t.slot, 1⟩, .read⟩

/-- The ticket may be known to the reader before publication. The slot bound prevents
wrap. On tag-space exhaustion this instance accepts no further publications. -/
def publish? (m : Raw bits) (v : Nat) : Option (Ticket bits × Raw bits) :=
  if h : m.payloads.size + 1 < 2^bits then
    let t : Ticket bits := ⟨m.payloads.size, h⟩
    some (t, (m.write v).store .release t.word)
  else none

/-- Erased polling needs one acquire load and one equality check. The source event
index, message history, and reader frontiers are semantic machinery. -/
def poll (m : Raw bits) (r : Reader) (t : Ticket bits) (rf : Nat) : Option (Reader × Option Loan) :=
  (m.load .acquire r rf).map fun (word, next) =>
    (next, if word = t.word then some t.loan else none)

private def entry (bits stamp : Nat) : Message bits :=
  if stamp = 0 then ⟨0, none⟩ else ⟨BitVec.ofNat bits stamp, some stamp⟩

/-- Each nonzero generation is written exactly once by its corresponding release. -/
structure Valid (m : Raw bits) : Prop where
  lengths : m.flag.size = m.payloads.size + 1
  fits : m.payloads.size < 2^bits
  origins : ∀ {rf msg}, m.flag[rf]? = some msg → msg = entry bits rf

theorem empty_valid (bits : Nat) : Valid (Raw.empty bits) := by
  constructor
  · rfl
  · exact Nat.two_pow_pos _
  · intro rf msg observed
    cases rf with
    | zero => simpa [Raw.empty, entry] using (Option.some.inj observed).symm
    | succ rf => simp [Raw.empty] at observed

theorem publish_valid {m next : Raw bits} {t : Ticket bits} (h : Valid m)
    (published : publish? m v = some (t, next)) : Valid next ∧ next.payloads[t.slot]? = some v := by
  unfold publish? at published; split at published
  next bound =>
    simp only [Option.some.injEq, Prod.mk.injEq] at published
    obtain ⟨rfl, rfl⟩ := published
    refine ⟨⟨by simp [Raw.store, Raw.write, h.lengths], by simpa [Raw.store, Raw.write] using bound,
      ?_⟩, by simp [Raw.store, Raw.write]⟩
    intro rf msg observed
    simp only [Raw.store, Raw.write, Array.size_push, Array.getElem?_push] at observed
    split at observed
    next newest =>
      subst rf
      cases observed
      simp [entry, h.lengths, Ticket.word]
    next => exact h.origins observed
  next => cases published

/-- Observing the publisher's new release is always sufficient for admission when
that reads-from choice is coherent with the reader's previous flag observations. -/
theorem publish_grants {m next : Raw bits} {t : Ticket bits} (h : Valid m)
    (published : publish? m v = some (t, next)) {r : Reader} (coherent : r.flagFront ≤ t.slot + 1) :
    poll next r t (t.slot + 1) =
      some (⟨t.slot + 1, max r.payloadFront (t.slot + 1)⟩, some t.loan) := by
  unfold publish? at published; split at published
  next bound =>
    simp only [Option.some.injEq, Prod.mk.injEq] at published
    obtain ⟨rfl, rfl⟩ := published
    simp only [poll, Raw.load, if_pos coherent, Raw.write, Raw.store, Array.size_push,
      Array.getElem?_push, h.lengths, ↓reduceIte, Option.map_some, Option.getD_some]
    simp
  next => cases published

/-- On a successful poll, the source of the observed word really is this ticket's
release. The receiver owns a read-only grant and the *raw* plain read returns this
cell's initialized value. This holds for every legal reads-from choice. -/
theorem poll_sound {m : Raw bits} (h : Valid m) {r next : Reader} {t : Ticket bits}
    {rf : Nat} {loan : Loan} (granted : poll m r t rf = some (next, some loan)) :
    rf = t.slot + 1 ∧ m.flag[rf]? = some ⟨t.word, some rf⟩ ∧ loan = t.loan ∧
    ∃ v, m.payloads[t.slot]? = some v ∧ m.plainRead next t.slot = .ok v := by
  by_cases coherent : r.flagFront ≤ rf
  case neg => simp [poll, Raw.load, coherent] at granted
  cases source : m.flag[rf]? with
  | none => simp [poll, Raw.load, coherent, source] at granted
  | some msg =>
    have rfLive : rf < m.flag.size := by
      by_cases live : rf < m.flag.size
      · exact live
      · simp [getElem?_neg m.flag rf live] at source
    obtain rfl := h.origins source
    have word : (entry bits rf).word = t.word := by
      by_cases same : (entry bits rf).word = t.word
      · exact same
      · simp [poll, Raw.load, coherent, source, same] at granted
    have fits : rf < 2^bits := by have := h.lengths; have := h.fits; omega
    have identifies : rf = t.slot + 1 := by
      have hw := congrArg BitVec.toNat word
      cases rf with
      | zero => simp [entry, Ticket.word, Nat.mod_eq_of_lt t.fitsWord] at hw
      | succ rf =>
        simpa [entry, Ticket.word, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt t.fitsWord] using hw
    subst rf
    have cell : t.slot < m.payloads.size := by have := h.lengths; omega
    obtain ⟨rfl, rfl⟩ : (⟨t.slot + 1, max r.payloadFront (t.slot + 1)⟩ : Reader) = next ∧
        t.loan = loan := by simpa [poll, Raw.load, coherent, source, entry, Ticket.word] using granted
    refine ⟨rfl, by simp [source, entry, Ticket.word], rfl, m.payloads[t.slot],
      Array.getElem?_eq_getElem cell, ?_⟩
    have seen : t.slot < max r.payloadFront (t.slot + 1) := by omega
    simp [Raw.plainRead, cell, seen]

/-- The library's client typing rule for obtaining a loan. The witness records a
successful raw acquire on this cell. Guessing a ready bit supplies no such rule. -/
inductive Grant (m : Raw bits) (next : Reader) (loan : Loan) : Prop where
  | acquire {r : Reader} {t : Ticket bits} {rf : Nat}
      (observed : poll m r t rf = some (next, some loan)) : Grant m next loan

theorem grant_read {m : Raw bits} (h : Valid m) (auth : Grant m r loan)
    {op : Memory.Instr} (use : loan.allows op) :
    op.action = .load ∧ (op.erase loan).addr.1 = 0 ∧
      ∃ v, m.payloads[(op.erase loan).addr.2]? = some v ∧
        m.plainRead r (op.erase loan).addr.2 = .ok v := by
  obtain ⟨ok⟩ := auth
  obtain ⟨_, _, rfl, v, cell, read⟩ := poll_sound h ok
  have bound := use.1
  have zero : op.index = 0 := by simp [Ticket.loan] at bound; omega
  have load : op.action = .load := by
    have mode := use.2
    cases act : op.action <;> simp_all [Ticket.loan, Memory.Loan.grants, Memory.Action.mode]
  exact ⟨load, rfl, v, by simpa [Memory.Instr.erase, Memory.Span.addr, Ticket.loan, zero] using cell,
    by simpa [Memory.Instr.erase, Memory.Span.addr, Ticket.loan, zero] using read⟩

namespace Examples

private def litmus (storeOrder : StoreOrder) (loadOrder : LoadOrder) := do
  let m := ((Raw.empty 2).write 42).store storeOrder 1
  let (word, r) ← m.load loadOrder {} 1
  return (word.toNat, m.firstAtomicRead r 0 .initial, m.plainRead r 0)

-- A stale initial value is a legal outcome for the *atomic* payload. An ordinary
-- concurrent payload read without the happens-before edge is a data race.
example : litmus .relaxed .relaxed = some (1, some 0, .error .dataRace) := rfl
example : litmus .relaxed .acquire = some (1, some 0, .error .dataRace) := rfl
example : litmus .release .relaxed = some (1, some 0, .error .dataRace) := rfl
example : litmus .release .acquire = some (1, none, .ok 42) := rfl

-- A cold reader can select either of two release stores of the same ready word.
-- Reading the first release orders slot zero but leaves slot one's write unordered.
private def reusedReady (rf : Nat) := do
  let first := ((Raw.empty 2).write 11).store .release 1
  let second := (first.write 22).store .release 1
  let (word, r) ← second.load .acquire {} rf
  return (word.toNat, second.plainRead r 1)

example : reusedReady 1 = some (1, .error .dataRace) ∧ reusedReady 2 = some (1, .ok 22) := ⟨rfl, rfl⟩

private def tagged := do
  let (_, first) ← publish? (Raw.empty 2) 11
  let (t, second) ← publish? first 22
  let (r, old) ← poll second {} t 1
  let (r, current) ← poll second r t 2
  return (old.isNone, current == some t.loan, second.plainRead r 1)

example : tagged = some (true, true, .ok 22) := rfl
example : (do let (_, m) ← publish? (Raw.empty 1) 11; publish? m 22).isNone := by decide

end Examples

end Colang.Publish
