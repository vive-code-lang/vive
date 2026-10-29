-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Progress

/-! A prepared finite dialogue over the two capacity-one providers used by `duplex_session.vive`. -/
namespace DuplexSession
open OwnedChannel

inductive Side where | left | right deriving DecidableEq

/-- The constructor fixes both local turns. Its value stands for the tagged payload. -/
inductive Turn (α : Type) where
  | fromLeft (value : α)
  | fromRight (value : α)

def outgoing (side : Side) : List (Turn α) → List α
  | [] => []
  | .fromLeft p :: rest => match side with
    | .left => p :: outgoing side rest
    | .right => outgoing side rest
  | .fromRight p :: rest => match side with
    | .right => p :: outgoing side rest
    | .left => outgoing side rest

structure State (α : Type) where
  left : List (Turn α)
  right : List (Turn α)
  toRight : World α
  toLeft : World α

/-- Both peers carry their own remaining turns. They select a lane by the turn's sender. -/
def attempt (s : State α) (actor : Side) : Bool × State α :=
  let localTurns := match actor with | .left => s.left | .right => s.right
  match localTurns with
  | [] => (false, s)
  | next :: rest =>
    let sender := match next with | .fromLeft _ => Side.left | .fromRight _ => Side.right
    let lane := match sender with | .left => s.toRight | .right => s.toLeft
    let (ok, lane') := step lane (if actor = sender then .send else .receive)
    if ok then
      let moved := match sender with | .left => {s with toRight := lane'} | .right => {s with toLeft := lane'}
      (true, match actor with | .left => {moved with left := rest} | .right => {moved with right := rest})
    else (false, s)

private def lane (xs : List α) (pending : Option α) (received : List α) : World α :=
  ⟨true, true, xs, pending, received⟩

def ready (rest : List (Turn α)) (lr rl : List α) : State α :=
  ⟨rest, rest, lane (outgoing .left rest) none lr, lane (outgoing .right rest) none rl⟩

def leftAhead (p : α) (rest : List (Turn α)) (lr rl : List α) : State α :=
  ⟨rest, .fromLeft p :: rest, lane (outgoing .left rest) (some p) lr,
    lane (outgoing .right rest) none rl⟩

def rightAhead (p : α) (rest : List (Turn α)) (lr rl : List α) : State α :=
  ⟨.fromRight p :: rest, rest, lane (outgoing .left rest) none lr,
    lane (outgoing .right rest) (some p) rl⟩

inductive Prepared : State α → Prop where
  | ready (rest : List (Turn α)) (lr rl : List α) : Prepared (DuplexSession.ready rest lr rl)
  | left (p : α) (rest : List (Turn α)) (lr rl : List α) : Prepared (leftAhead p rest lr rl)
  | right (p : α) (rest : List (Turn α)) (lr rl : List α) : Prepared (rightAhead p rest lr rl)

private theorem left_send (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (ready (.fromLeft p :: rest) lr rl) .left = (true, leftAhead p rest lr rl) := rfl
private theorem right_wait (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (ready (.fromLeft p :: rest) lr rl) .right = (false, ready (.fromLeft p :: rest) lr rl) := rfl
private theorem right_send (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (ready (.fromRight p :: rest) lr rl) .right = (true, rightAhead p rest lr rl) := rfl
private theorem left_wait (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (ready (.fromRight p :: rest) lr rl) .left = (false, ready (.fromRight p :: rest) lr rl) := rfl
private theorem right_receive (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (leftAhead p rest lr rl) .right = (true, ready rest (p :: lr) rl) := rfl
private theorem left_receive (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (rightAhead p rest lr rl) .left = (true, ready rest lr (p :: rl)) := rfl
private theorem left_wait_ahead (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (leftAhead p rest lr rl) .left = (false, leftAhead p rest lr rl) := by
  cases rest with
  | nil => rfl
  | cons t ts => cases t <;> rfl
private theorem right_wait_ahead (p : α) (rest : List (Turn α)) (lr rl : List α) :
    attempt (rightAhead p rest lr rl) .right = (false, rightAhead p rest lr rl) := by
  cases rest with
  | nil => rfl
  | cons t ts => cases t <;> rfl

def remaining (s : State α) := s.left.length + s.right.length

/-- All interleavings preserve the canonical forms, including attempts by the waiting peer. -/
theorem prepared_attempt {s : State α} (h : Prepared s) (actor : Side) : Prepared (attempt s actor).2 := by
  cases h with
  | ready rest lr rl =>
    cases rest with
    | nil => cases actor <;> exact .ready [] lr rl
    | cons t rest => cases t <;> cases actor <;>
        simp only [left_send, right_wait, right_send, left_wait] <;> constructor
  | left p rest lr rl => cases actor <;> simp only [left_wait_ahead, right_receive] <;> constructor
  | right p rest lr rl => cases actor <;> simp only [left_receive, right_wait_ahead] <;> constructor

theorem prepared_history {s : State α} (h : Prepared s) (polls : List Side) :
    Prepared (polls.foldl (fun current actor => (attempt current actor).2) s) := by
  induction polls generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (prepared_attempt h a)

/-- Exactly one peer can make progress. The other peer’s poll leaves the state unchanged. -/
theorem next_turn {s : State α} (h : Prepared s) (unfinished : remaining s ≠ 0) :
    ∃ actor, (attempt s actor).1 = true ∧ remaining (attempt s actor).2 + 1 = remaining s ∧
      ∀ other, other ≠ actor → attempt s other = (false, s) := by
  cases h with
  | ready rest lr rl =>
    cases rest with
    | nil => exact False.elim (unfinished rfl)
    | cons t rest =>
      cases t with
      | fromLeft p =>
        refine ⟨.left, rfl, ?_, ?_⟩
        · rw [left_send]
          simp [remaining, leftAhead, ready] <;> omega
        · intro other distinct
          cases other <;> simp_all [right_wait]
      | fromRight p =>
        refine ⟨.right, rfl, ?_, ?_⟩
        · rw [right_send]
          simp [remaining, rightAhead, ready] <;> omega
        · intro other distinct
          cases other <;> simp_all [left_wait]
  | left p rest lr rl =>
    refine ⟨.right, rfl, ?_, ?_⟩
    · rw [right_receive]
      simp [remaining, leftAhead, ready] <;> omega
    · intro other distinct
      cases other <;> simp_all [left_wait_ahead]
  | right p rest lr rl =>
    refine ⟨.left, rfl, ?_, ?_⟩
    · rw [left_receive]
      simp [remaining, rightAhead, ready] <;> omega
    · intro other distinct
      cases other <;> simp_all [right_wait_ahead]

/-- A prepared poll conserves each physical lane’s FIFO stream separately. -/
theorem delivery_order {s : State α} (h : Prepared s) (actor : Side) :
    (attempt s actor).2.toRight.deliveryOrder = s.toRight.deliveryOrder ∧
    (attempt s actor).2.toLeft.deliveryOrder = s.toLeft.deliveryOrder := by
  cases h with
  | ready rest lr rl =>
    cases rest with
    | nil => cases actor <;> exact ⟨rfl, rfl⟩
    | cons t rest =>
      cases t <;> cases actor <;> simp only [left_send, right_wait, right_send, left_wait] <;>
        simp [World.deliveryOrder, ready, leftAhead, rightAhead, lane, outgoing, List.append_assoc]
  | left p rest lr rl =>
    cases actor <;> simp only [left_wait_ahead, right_receive] <;>
      simp [World.deliveryOrder, ready, leftAhead, lane, List.append_assoc]
  | right p rest lr rl =>
    cases actor <;> simp only [left_receive, right_wait_ahead] <;>
      simp [World.deliveryOrder, ready, rightAhead, lane, List.append_assoc]

theorem delivery_history {s : State α} (h : Prepared s) (actors : List Side) :
    let final := actors.foldl (fun current actor => (attempt current actor).2) s
    final.toRight.deliveryOrder = s.toRight.deliveryOrder ∧
    final.toLeft.deliveryOrder = s.toLeft.deliveryOrder := by
  induction actors generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    have tailOrder := ih (prepared_attempt h a)
    have one := delivery_order h a
    exact ⟨tailOrder.1.trans one.1, tailOrder.2.trans one.2⟩

inductive Run : State α → List Side → State α → Prop where
  | nil : Run s [] s
  | cons : attempt s actor = (true, next) → Run next rest final → Run s (actor :: rest) final

private theorem stopped {s : State α} (h : Prepared s) (zero : remaining s = 0) (actor : Side) :
    attempt s actor = (false, s) := by
  cases h with
  | ready rest lr rl =>
    cases rest with
    | nil => cases actor <;> rfl
    | cons t rest => simp [remaining, ready] at zero
  | left p rest lr rl => simp [remaining, leftAhead] at zero
  | right p rest lr rl => simp [remaining, rightAhead] at zero

private theorem work_after_success {s next : State α} (h : Prepared s)
    (success : attempt s actor = (true, next)) : remaining next + 1 = remaining s := by
  have unfinished : remaining s ≠ 0 := by
    intro zero
    have no := stopped h zero actor
    rw [success] at no
    have impossible : true = false := congrArg Prod.fst no
    cases impossible
  obtain ⟨enabled, _, count, wait⟩ := next_turn h unfinished
  by_cases same : actor = enabled
  · subst enabled
    simpa [success] using count
  · have no := wait actor same
    rw [success] at no
    have impossible : true = false := congrArg Prod.fst no
    cases impossible

private theorem prepared_success {s next : State α} (h : Prepared s) (success : attempt s actor = (true, next)) :
    Prepared next := by
  simpa [success] using prepared_attempt h actor

/-- Any successful run that finishes has the same length, regardless of the scheduler. -/
theorem Run.count {s final : State α} {turns : List Side} (run : Run s turns final)
    (h : Prepared s) : turns.length + remaining final = remaining s := by
  induction run with
  | nil => simp
  | cons success _ ih =>
    have rest := ih (prepared_success h success)
    have decreased := work_after_success h success
    simp only [List.length_cons]
    omega

/-- Both actors complete a global plan in exactly two successful operations per packet. -/
theorem finish (plan : List (Turn α)) (lr rl : List α) :
    ∃ turns, turns.length = 2 * plan.length ∧
      Run (ready plan lr rl) turns
        (ready [] ((outgoing .left plan).reverse ++ lr) ((outgoing .right plan).reverse ++ rl)) := by
  induction plan generalizing lr rl with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons t rest ih =>
    cases t with
    | fromLeft p =>
      obtain ⟨actors, count, tail⟩ := ih (p :: lr) rl
      refine ⟨.left :: .right :: actors, ?_, ?_⟩
      · simp only [List.length_cons] <;> omega
      · simpa [outgoing, List.append_assoc] using
          Run.cons (left_send p rest lr rl) (Run.cons (right_receive p rest lr rl) tail)
    | fromRight p =>
      obtain ⟨actors, count, tail⟩ := ih lr (p :: rl)
      refine ⟨.right :: .left :: actors, ?_, ?_⟩
      · simp only [List.length_cons] <;> omega
      · simpa [outgoing, List.append_assoc] using
          Run.cons (right_send p rest lr rl) (Run.cons (left_receive p rest lr rl) tail)

/-- The empty terminal state permits all four provider closes. -/
theorem close_finished (lr rl : List α) :
    let final := ready ([] : List (Turn α)) lr rl
    (step final.toRight .closeSender).1 = true ∧
    (step final.toLeft .closeSender).1 = true ∧
    (step (step final.toRight .closeSender).2 .closeReceiver).1 = true ∧
    (step (step final.toLeft .closeSender).2 .closeReceiver).1 = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

#print axioms prepared_history
#print axioms next_turn
#print axioms delivery_history
#print axioms Run.count
#print axioms finish
#print axioms close_finished
end DuplexSession
