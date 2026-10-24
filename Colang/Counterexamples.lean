import Std

/-!
Two independent boundaries on safety claims. The first machine has finite
tasks, unbounded asynchronous channels carrying unit, and no cancellation or
external producers. Any task can take the next step. The second model has a
local caller and an external non-idempotent operation. The wait-order rule
specializes the priority idea in [Padovani](https://arxiv.org/abs/1312.2698).
The two failure histories use the RPC distinction in
[Birrell and Nelson](https://birrell.org/andrew/papers/ImplementingRPC.pdf).
-/
namespace Colang.Counterexamples

namespace Waiting

inductive Action where
  | send (channel : Nat)
  | recv (channel : Nat)
  deriving DecidableEq, Repr

abbrev Task := List Action

local instance : BEq Task := instBEqOfDecidableEq

structure World where
  tasks : List Task
  mail : List Nat
  deriving Repr

def deliver (mail : List Nat) : Action → Option (List Nat)
  | .send c => some (c :: mail)
  | .recv c => if c ∈ mail then some (mail.erase c) else none

/-- Choose any task, consume its head instruction, and return its continuation
to the pool. The order of the pool does not constrain the scheduler. -/
inductive Step : World → World → Prop where
  | run {ts mail mail' op k}
      (pick : op :: k ∈ ts) (take : deliver mail op = some mail') :
      Step ⟨ts, mail⟩ ⟨k :: ts.erase (op :: k), mail'⟩

/-- All undischarged receives have matching messages or sends, counting multiplicity. -/
def Balanced (w : World) := ∀ c,
  w.tasks.flatten.count (.recv c) = w.mail.count c + w.tasks.flatten.count (.send c)

def MustOrder (rank : Nat → Nat) : Action → Action → Prop
  | .recv c, .send d => rank c < rank d
  | _, _ => True

def Ranked (rank : Nat → Nat) (w : World) :=
  ∀ t ∈ w.tasks, t.Pairwise (MustOrder rank)

private theorem can_step (w : World) :
    (∃ v, Step w v) ↔ ∃ op k, op :: k ∈ w.tasks ∧ (deliver w.mail op).isSome := by
  constructor
  · rintro ⟨_, step⟩
    cases step with
    | run pick take =>
      exact ⟨_, _, pick, by simp [take]⟩
  · rintro ⟨op, k, head, ready⟩
    cases h : deliver w.mail op with
    | none => simp [h] at ready
    | some mail => exact ⟨_, .run head h⟩

/-- A blocked task waiting on c needs an outstanding sender of c. If that task
is also blocked, it must wait on a channel of strictly lower rank. -/
theorem progress {w : World} {rank : Nat → Nat} (bal : Balanced w) (order : Ranked rank w)
    (work : w.tasks.flatten ≠ []) : ∃ v, Step w v := by
  have receives : ∀ n c k, rank c = n → .recv c :: k ∈ w.tasks → ∃ v, Step w v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro c k eq head
      by_cases waiting : c ∈ w.mail
      · exact (can_step _).mpr ⟨_, _, head, by simp [deliver, waiting]⟩
      · have rc := List.count_pos_iff.mpr (List.mem_flatten_of_mem head (.head k))
        rw [bal c, List.count_eq_zero_of_not_mem waiting, Nat.zero_add] at rc
        obtain ⟨producer, hp, sending⟩ := List.mem_flatten.mp (List.count_pos_iff.mp rc)
        cases producer with
        | nil => contradiction
        | cons op tail =>
          cases op with
          | send d => exact (can_step _).mpr ⟨_, _, hp, rfl⟩
          | recv d =>
            have inTail : .send c ∈ tail := by simpa using sending
            have lt : rank d < rank c := List.rel_of_pairwise_cons (order _ hp) inTail
            exact ih (rank d) (eq ▸ lt) d tail rfl hp
  have ⟨_, mem⟩ := List.exists_mem_of_ne_nil _ work
  obtain ⟨t, ht, done⟩ := List.mem_flatten.mp mem
  cases t with
  | nil => contradiction
  | cons op tail =>
    cases op with
    | send c => exact (can_step _).mpr ⟨_, _, ht, rfl⟩
    | recv c => exact receives _ c tail rfl ht

theorem preserved {w v : World} {rank : Nat → Nat} (step : Step w v)
    (bal : Balanced w) (order : Ranked rank w) : Balanced v ∧ Ranked rank v := by
  cases step with
  | @run ts mail mail' op k member take =>
    let others := ts.erase (op :: k)
    have pick : ts.Perm ((op :: k) :: others) := List.perm_cons_erase member
    constructor
    · intro c
      have b := bal c
      change ts.flatten.count (.recv c) = mail.count c + ts.flatten.count (.send c) at b
      rw [pick.flatten.count_eq _, pick.flatten.count_eq _] at b
      change (k :: others).flatten.count (.recv c) = mail'.count c +
        (k :: others).flatten.count (.send c)
      cases op with
      | send d =>
        simp only [deliver, Option.some.injEq] at take
        subst mail'
        by_cases h : d = c <;> simp_all [List.count_cons] <;> omega
      | recv d =>
        simp only [deliver] at take
        split at take
        next present =>
          injection take with same
          subst mail'
          have pos := List.count_pos_iff.mpr present
          by_cases h : d = c
          · subst d
            simp [List.count_cons] at b ⊢
            omega
          · simp [List.count_cons, List.count_erase, h, Ne.symm h] at b ⊢
            omega
        next => contradiction
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | member
      · exact (order _ (pick.mem_iff.mpr (.head _))).of_cons
      · exact order _ (pick.mem_iff.mpr (.tail _ member))

/-- This decreasing measure bounds every schedule, including adversarial ones. -/
theorem step_consumes_one {w v : World} (step : Step w v) :
    w.tasks.flatten.length = v.tasks.flatten.length + 1 := by
  cases step with
  | run pick _ =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (List.perm_cons_erase pick).flatten.length_eq

/-- Independent finite oracle. Enumerate competing deliveries as well as
different task orders. An empty mailbox and empty programs mark success. -/
private def advance (w : World) : Task → Option World
  | [] => none
  | op :: k => (deliver w.mail op).map fun mail => ⟨k :: w.tasks.erase (op :: k), mail⟩

def successors (w : World) := w.tasks.filterMap (advance w)

private theorem mem_successors {w v} : v ∈ successors w ↔ Step w v := by
  constructor
  · intro h
    obtain ⟨t, member, advanced⟩ := List.mem_filterMap.mp h
    cases t with
    | nil => contradiction
    | cons op k =>
      cases e : deliver w.mail op with
      | none => simp [advance, e] at advanced
      | some mail =>
        simp [advance, e] at advanced
        subst v
        exact .run member e
  · intro step
    cases step with
    | run pick delivered => exact List.mem_filterMap.mpr ⟨_, pick, by simp [advance, delivered]⟩

private theorem moves_iff {w} : successors w ≠ [] ↔ ∃ v, Step w v := by
  constructor
  · intro h
    obtain ⟨v, member⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨v, mem_successors.mp member⟩
  · rintro ⟨v, h⟩ empty
    have := mem_successors.mpr h
    simp [empty] at this

inductive AllFinish : World → Prop where
  | done {w : World} (empty : w.tasks.flatten = []) (drained : w.mail = []) : AllFinish w
  | next {w : World} (moves : ∃ v, Step w v) (rest : ∀ v, Step w v → AllFinish v) : AllFinish w

private theorem at_end {w : World} (empty : w.tasks.flatten = []) : AllFinish w ↔ w.mail = [] := by
  constructor
  · intro h
    cases h with
    | done _ drained => exact drained
    | next moves _ =>
      obtain ⟨v, h⟩ := moves
      have := step_consumes_one h
      simp [empty] at this
  · exact AllFinish.done empty

theorem ranked_finishes {w : World} {rank : Nat → Nat} (bal : Balanced w)
    (order : Ranked rank w) : AllFinish w := by
  by_cases empty : w.tasks.flatten = []
  · apply AllFinish.done empty
    cases mail : w.mail with
    | nil => rfl
    | cons c _ =>
      have b := bal c
      simp [empty, mail] at b
  · apply AllFinish.next (progress bal order empty)
    intro v step
    obtain ⟨balanced, ranked⟩ := preserved step bal order
    exact ranked_finishes balanced ranked
termination_by w.tasks.flatten.length
decreasing_by
  have := step_consumes_one step
  omega

private def auditFuel : Nat → World → Bool
  | 0, w => w.tasks.flatten.isEmpty && w.mail.isEmpty
  | n + 1, w =>
    if w.tasks.flatten.isEmpty then w.mail.isEmpty
    else let next := successors w
         !next.isEmpty && next.all (auditFuel n)

def audit (w : World) : Bool := auditFuel w.tasks.flatten.length w

/-- Exhaustive checking decides universal completion in this fragment. The
instruction count is a complete search bound fixed by the input program. -/
theorem audit_iff (w : World) : audit w = true ↔ AllFinish w := by
  have exactFuel : ∀ n w, w.tasks.flatten.length ≤ n → (auditFuel n w = true ↔ AllFinish w) := by
    intro n
    induction n with
    | zero =>
      intro w enough
      have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
      simp [auditFuel, empty, at_end empty]
    | succ n ih =>
      intro w enough
      by_cases empty : w.tasks.flatten = []
      · simp [auditFuel, empty, at_end empty]
      · simp [auditFuel, empty, moves_iff, mem_successors]
        constructor
        · rintro ⟨moves, all⟩
          refine .next moves fun v s => (ih v ?_).mp (all v s)
          have := step_consumes_one s
          omega
        · intro h
          cases h with
          | done e _ => contradiction
          | next moves rest =>
            refine ⟨moves, fun v s => (ih v ?_).mpr (rest v s)⟩
            have := step_consumes_one s
            omega
  exact exactFuel _ w (Nat.le_refl _)

def crossed : World := ⟨[[.recv 0, .send 1], [.recv 1, .send 0]], []⟩

theorem crossed_balanced : Balanced crossed := by
  intro c
  by_cases h : c = 0 <;> by_cases g : c = 1 <;> simp_all [crossed, List.count_cons] <;> omega

theorem crossed_stuck : ¬ ∃ v, Step crossed v := by
  rw [can_step]
  rintro ⟨op, k, inTask, ready⟩
  simp [crossed] at inTask
  rcases inTask with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [crossed, deliver] at ready

theorem crossed_unrankable : ¬ ∃ rank, Ranked rank crossed := by
  rintro ⟨rank, h⟩
  have l := h [.recv 0, .send 1] (by simp [crossed])
  have r := h [.recv 1, .send 0] (by simp [crossed])
  simp [MustOrder] at l r
  omega

example : audit crossed = false := by decide

/-- Reordering one task keeps the bidirectional channel topology. -/
example : Ranked id ⟨[[.recv 0, .send 1], [.send 0, .recv 1]], []⟩ := by
  intro t ht
  rcases (by simpa using ht : t = [.recv 0, .send 1] ∨ t = [.send 0, .recv 1]) with rfl | rfl
  all_goals simp [MustOrder]

/-- The same two runtime channels carry two rounds of a request/reply protocol.
A rank per channel would impose both 0 < 1 and 1 < 0 on their respective ranks. -/
def twoRounds : World :=
  ⟨[[.recv 0, .send 1, .recv 0, .send 1], [.send 0, .recv 1, .send 0, .recv 1]], []⟩

theorem twoRounds_unrankable : ¬ ∃ rank, Ranked rank twoRounds := by
  rintro ⟨rank, h⟩
  have server := h [.recv 0, .send 1, .recv 0, .send 1] (by simp [twoRounds])
  have client := h [.send 0, .recv 1, .send 0, .recv 1] (by simp [twoRounds])
  simp [MustOrder] at server client
  omega

theorem twoRounds_complete : AllFinish twoRounds := (audit_iff twoRounds).mp (by decide)

/-- Two tasks contend for the first message on channel 0. If the task sending
the acknowledgment on 1 wins, all paths remaining finish. If the other task
wins, the producer and acknowledgment sender deadlock. -/
def competing : World :=
  ⟨[[.send 0, .recv 1, .send 0], [.recv 0, .send 1], [.recv 0]], []⟩

example : ((successors competing).flatMap successors).map audit = [true, false] ∧
    audit competing = false := by decide

end Waiting

namespace External

inductive Fate where
  | notDelivered
  | committedReplyLost

inductive Observation where
  | timeout

def observe : Fate → Observation := fun _ => .timeout

def committed : Fate → Nat
  | .notDelivered => 0
  | .committedReplyLost => 1

/-- Even under reliable delivery of every retry, a caller deciding how many
more requests to send cannot ensure exactly one external commit in both runs. -/
theorem no_exactly_once_recovery :
    ¬ ∃ retry : Observation → Nat, ∀ f, committed f + retry (observe f) = 1 := by
  rintro ⟨retry, ok⟩
  have lost := ok .notDelivered
  have done_ := ok .committedReplyLost
  simp [committed, observe] at lost done_
  omega

end External
end Colang.Counterexamples
