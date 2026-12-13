-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Framed.Consumption

namespace Vive.Compiler.Correspondence.Framed.TaskDuty
open Core Reference
open Frame.Order (Actual Event Performs)

/-- Project only the two zero-field operations on the selected ticket. -/
def signal (slot : Nat) : Op → Option Bool
  | .pack i [] => if i == slot then some true else none
  | .unpack i [] => if i == slot then some false else none
  | _ => none

theorem marked_success (mark : signal slot op = some event)
    (ran : Performs graph dec policy s op sample ok t) : ok = true := by
  have eq : op = .pack slot [] ∨ op = .unpack slot [] := by
    unfold signal at mark
    split at mark <;> simp_all
  rcases eq with rfl | rfl <;> cases ran
  all_goals first
    | contradiction
    | rename_i run; exact (runOp_outcome run).resolve_right (by intro h; contradiction)
    | rename_i scheduled; cases scheduled

/-- A repeat produces an invalid state that no future event can repair. -/
def advance (event state : Option Bool) : Option Bool :=
  match event with
  | none => state
  | some b => if state = some (!b) then some b else none

def flow (slot : Nat) : Consumer (Option Bool) :=
  ⟨slot, some false, fun op _ s => advance (signal slot op) s, (· == some false)⟩

def returned (q : CheckedProc) (pc : Nat) := (q.code[pc]? : Option Instr) matches some (.ret _)

def Settled (slot : Nat) (g : Checked) (q : CheckedProc) :=
  ∀ pc state, (flow slot).Seen g q pc state → returned q pc = true → (flow slot).ready state = true

def certify (slot : Nat) (g : Checked) (q : CheckedProc) : Result (PLift (Settled slot g q)) :=
  (flow slot).checkAt g q (returned q) "task issuance and observation do not alternate"

/-- Retain the ticket events alongside the concrete caller history. -/
inductive History (slot : Nat) (g : Checked) (q : CheckedProc) (policy : RunPolicy) (initial : Slots) :
    Nat → Slots → List Event → List Bool → Prop where
  | start : History slot g q policy initial 0 initial [] []
  | jump (prior : History slot g q policy initial pc s log labels)
      (hit : q.code[pc]? = some (.jump dst)) :
      History slot g q policy initial dst s log labels
  | act (prior : History slot g q policy initial pc s log labels)
      (hit : q.code[pc]? = some (.step op y n))
      (ran : Performs g q.decl policy s op event ok t) :
      History slot g q policy initial (if ok then y else n) t (log ++ [event])
        (labels ++ (signal slot op).toList)

theorem recorded (slot : Nat) (run : Actual g q policy initial pc s events) :
    ∃ labels, History slot g q policy initial pc s events labels := by
  induction run with
  | start => exact ⟨[],.start⟩
  | jump _ hit ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.jump h hit⟩
  | act _ hit ran ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.act h hit ran⟩
  | localTransfer _ no => contradiction

private def pattern (n : Nat) (pending : Bool) :=
  (List.replicate n [true,false]).flatten ++ (if pending then [true] else [])

private theorem extend (well : ∀ b, st = some b → ∃ n, xs = pattern n b) :
    ∀ b, advance event st = some b → ∃ n, xs ++ event.toList = pattern n b := by
  intro b step
  cases event with
  | none => simpa using well b step
  | some k =>
    simp only [advance] at step
    split at step
    · rename_i before
      cases Option.some.inj step
      obtain ⟨n,rfl⟩ := well (!b) before
      cases b
      · refine ⟨n+1,?_⟩
        simp [pattern, List.replicate_succ', List.append_assoc]
      · exact ⟨n,by simp [pattern]⟩
    · contradiction

private theorem track (h : History slot g q policy init pc s events labels) :
    ∃ st, (flow slot).Seen g q pc st ∧ ∀ b, st = some b → ∃ n, labels = pattern n b := by
  induction h with
  | start =>
    refine ⟨_, .initial, ?_⟩
    intro b hb
    cases Option.some.inj hb
    exact ⟨0,rfl⟩
  | jump _ hit ih => obtain ⟨_,seen,shape⟩ := ih; exact ⟨_,seen.jump hit,shape⟩
  | act _ hit ran ih => obtain ⟨_,seen,shape⟩ := ih; exact ⟨_,seen.act hit ran,extend shape⟩

/-- Every ordinary completion has exactly one observation per issuance,
    even when a loop visits this task binding repeatedly. -/
theorem Settled.once (ready : Settled slot g q) (ret : q.code[pc]? = some (.ret ok))
    (h : History slot g q policy init pc s events labels) :
    ∃ n, labels = (List.replicate n [true,false]).flatten := by
  obtain ⟨st,seen,shape⟩ := track h
  have done := ready pc st seen (by simp [returned,ret])
  have free : st = some false := by simpa [flow] using done
  simpa [pattern] using shape false free

end Vive.Compiler.Correspondence.Framed.TaskDuty
