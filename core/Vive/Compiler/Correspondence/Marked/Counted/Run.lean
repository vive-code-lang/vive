-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Marked.Counted.Source

/-!
# Finite histories through repeated counted-loop scopes

An invocation performs its initial phase, any number of completed
rounds, and a final phase containing the observed return or request.
Each handoff assigns the next frame exactly the lexical values at
that point. The final phase uses the same ownership contract as
an ordinary body, including cleanup on an early return.
-/
namespace Vive.Compiler.Correspondence.Marked.Counted
open Core Reference Body

private theorem choose (seen : Arrives env values (.test t fun b => if b then y else n) trace) :
    Arrives env values y trace ∨ Arrives env values n trace := by
  cases seen with
  | test val tail =>
    rename_i bit
    cases bit
    · exact .inr tail
    · exact .inl tail

private theorem guard (seen : Arrives env values (Domain.guard bounds v y n) trace) :
    Arrives env values y trace ∨ Arrives env values n trace := by
  unfold Domain.guard Domain.select at seen
  by_cases lo : bounds.lower = 0 <;> by_cases hi : bounds.upper = UInt64.ofNat (2^64-1)
  · simp only [lo,hi,if_true] at seen
    exact .inl seen
  · simp only [lo,hi,if_true,if_false] at seen
    exact choose seen
  · simp only [lo,hi,if_true,if_false] at seen
    exact choose seen
  · simp only [lo,hi,if_false] at seen
    exact (choose seen).elim choose Or.inr

private theorem settled (seen : Arrives env values (settle ports index pending mode) trace) : False := by
  induction pending generalizing index mode trace with
  | nil => cases mode <;> cases seen
  | cons _ _ ih =>
    cases seen with
    | call _ _ tail =>
      cases mode with
      | trap => exact ih tail
      | error _ => exact (guard tail).elim (fun x => ih x) (fun x => ih x)

private theorem reached (seen : Arrives env values (Script.protocol ports index script) trace) :
    Evaluates env script trace (.again values) := by
  induction script generalizing trace index with
  | unsupported => cases seen
  | stop x =>
    cases x with
    | success | output => cases seen
    | cleanup => exact (settled seen).elim
    | unwind => exact (Unwind.noIteration seen).elim
    | again refs => cases seen; exact .stop
  | call _ _ _ ih =>
    cases seen with
    | call target given rest => exact .call target given (ih _ rest)
  | test _ _ ih =>
    cases seen with
    | test value rest => exact .test value (ih _ rest)

/-- A sequence of complete transfers followed by the final observation,
each interpreted with the input words and replies of its own phase. -/
inductive Performs (plan : Plan) (point : Observation) : Bool → Slots → List Exchange → Prop where
  | finish (ok : (plan.phase initial).Conforms ⟨slots,calls⟩ point) :
      Performs plan point initial slots calls
  | again (end_ : Evaluates ⟨slots,before ++ tail⟩ (plan.phase initial).script before (.again values))
      (transfer : Fits ⟨slots,before ++ tail⟩ values next)
      (step : plan.cursor.Transfer initial slots next)
      (more : Performs plan point false next tail) :
      Performs plan point initial slots (before ++ tail)

structure Validation (p : Checked) (q : CheckedProc) (pos : Nat) (empty : List Nat) (plan : Plan) : Prop where
  initial : PhaseCheck (some p) q 0 (vacancies q) (some ⟨pos,empty,plan.cursor,true⟩)
    (plan.initial.script.protocol plan.initial.ports 0)
  round : PhaseCheck (some p) q pos empty (some ⟨pos,empty,plan.cursor,false⟩)
    (plan.round.script.protocol plan.round.ports 0)

variable {policy : RunPolicy}

private theorem Validation.visit (cert : Validation p q pos empty plan)
    (width : slots.size = q.decl.slots.length) (vacant : EmptyAt slots empty)
    (run : Observes p policy oracle q pos slots m h calls point n k) :
    Performs plan point false slots calls := by
  rcases cert.round.passes (.inr rfl) width vacant run with finish | ⟨head,eq,restart⟩
  · exact .finish (plan.round.conforms finish)
  · cases Option.some.inj eq
    obtain ⟨before,tail,values,next,_,_,parts,hit,progress,fit,size,empty_,more⟩ := restart
    have less := Cursor.Advances.decreases progress
    have later := cert.visit size empty_ more
    subst calls
    exact .again (reached hit) fit progress later
termination_by plan.cursor.remaining slots
decreasing_by
  change plan.cursor.remaining next + 1 = plan.cursor.remaining slots at less
  omega

theorem Validation.performs (cert : Validation p q pos empty plan) (arity : args.size = q.decl.args.length)
    (run : Observes p policy oracle q 0 (entrySlots q args) m h calls point n k) :
    Performs plan point true (entrySlots q args) calls := by
  have width : (entrySlots q args).size = q.decl.slots.length := by simp [entrySlots,Proc.slots,arity]
  rcases cert.initial.passes (.inr rfl) width (vacancies_enter q arity) run with finish | ⟨head,eq,restart⟩
  · exact .finish (plan.initial.conforms finish)
  · cases Option.some.inj eq
    obtain ⟨_,_,_,_,_,_,rfl,hit,progress,fit,size,empty_,more⟩ := restart
    exact .again (reached hit) fit progress (cert.visit size empty_ more)

/-- The direct replies of exactly `k` completed iterations precede
the still-available suffix. At each boundary the lexical assignments
describe the incoming frame of the next iteration. -/
inductive Rounds (plan : Plan) : Nat → Slots → List Exchange → Slots → List Exchange → Prop where
  | nil : Rounds plan 0 slots calls slots calls
  | cons (completed : Evaluates ⟨slots,before ++ tail⟩ plan.round.script before (.again values))
      (bindings : Fits ⟨slots,before ++ tail⟩ values next) (step : plan.cursor.Advances slots next)
      (later : Rounds plan k next tail last rest) :
      Rounds plan (k+1) slots (before ++ tail) last rest

theorem Rounds.remaining (rounds : Rounds plan k slots calls last tail) :
    k + plan.cursor.remaining last = plan.cursor.remaining slots := by
  induction rounds with
  | nil => simp
  | cons _ _ step _ ih => have := step.decreases; omega

/-- After k iterations the index is the initial index plus k, with
the same captured endpoint. The equation is in natural numbers. -/
theorem Rounds.index (rounds : Rounds plan k slots calls last tail)
    (current : slots[plan.cursor.index]! = some (.word i))
    (bound : slots[plan.cursor.endpoint]! = some (.word n)) :
    ∃ j, last[plan.cursor.index]! = some (.word j) ∧
      j.toNat = i.toNat + k ∧ last[plan.cursor.endpoint]! = some (.word n) := by
  induction rounds generalizing i with
  | nil => exact ⟨_,current,rfl,bound⟩
  | cons _ _ step _ ih =>
    obtain ⟨_,_,_,old,endpoint,_,next,retained,add⟩ := step
    cases old.symm.trans current
    cases endpoint.symm.trans bound
    obtain ⟨j,last,count,n⟩ := ih next retained
    exact ⟨j,last,by omega,n⟩

private theorem Performs.rounds (run : Performs plan point first slots calls) (visit_ : first = false) :
    ∃ k last tail, Rounds plan k slots calls last tail ∧ plan.round.Conforms ⟨last,tail⟩ point := by
  induction run with
  | finish done => cases visit_; exact ⟨0,_,_,.nil,done⟩
  | again completed fit step _ ih =>
    cases visit_
    obtain ⟨k,_,_,all,done⟩ := ih rfl
    exact ⟨k+1,_,_,.cons completed fit step all,done⟩

/-- A request or return belongs to the initial phase or a
position in the captured interval after a sequence of complete
iterations. The final phase carries the usual issuance or disposition
contract with its own exact inputs and finalizer replies. -/
theorem Performs.observation (run : Performs plan point true slots calls) :
    plan.initial.Conforms ⟨slots,calls⟩ point ∨
    ∃ before rest values start k last tail,
      calls = before ++ rest ∧ Evaluates ⟨slots,calls⟩ plan.initial.script before (.again values) ∧
      Fits ⟨slots,calls⟩ values start ∧ start[plan.cursor.index]! = some (.word 0) ∧
      Rounds plan k start rest last tail ∧ k ≤ plan.cursor.remaining start ∧
      plan.round.Conforms ⟨last,tail⟩ point := by
  cases run with
  | finish done => exact .inl done
  | again completed fit step later =>
    obtain ⟨k,last,tail,rounds,done⟩ := later.rounds rfl
    have := rounds.remaining
    exact .inr ⟨_,_,_,_,k,last,tail,rfl,completed,fit,step,rounds,by omega,done⟩

end Vive.Compiler.Correspondence.Marked.Counted
