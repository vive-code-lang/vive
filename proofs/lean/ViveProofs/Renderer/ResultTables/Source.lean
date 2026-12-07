-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ResultTables.Check
import ViveProofs.Renderer.Groups.Execution
import ViveProofs.Renderer.Words.Progress
import Vive.Core.Reference.Library.Execution

/-! Count the instructions in the selected route and preserve the
    frame typing and call history along its comparisons and writes. -/
namespace ViveProofs.Renderer.ResultTables
open Vive.Core Reference Reference.Machine
open Vive.Core.ResultTables
open Renderer.Workers
open Renderer.Groups (Steps)

variable {p : Checked} {q : CheckedProc} {m : Memory} {s : Slots} {stack : List Continuation}
variable {plan : Plan}
variable {policy : RunPolicy} {notes : Typing.Notes} {root : String} {initial : Slots} {supply : Provider.Supply}

def writeAll (slots : Slots) : Writes → Slots
  | [] => slots
  | (i,v)::more => writeAll (slots.set! i (some (.word v))) more

theorem reads (claim : Claim q pc plan ends) (typed : Typing.WellTyped p root notes)
    (ready : Ready p root notes q pc s) (bound : plan.slot < s.size) : Present s plan.slot := by
  have start := claim 0
  generalize q.code.size = budget at start
  cases start with
  | test site _ =>
    cases site with
    | left h | right h =>
      exact ready.supplied _ (Words.compare_uses typed ready h _ (by simp [Words.ids])) bound

private abbrev At (p : Checked) (q : CheckedProc) (root : String) (notes : Typing.Notes)
    (policy : RunPolicy) (supply : Provider.Supply) (initial : Slots) (pc : Nat) (s : Slots) :=
  Ready p root notes q pc s ∧ Provider.History p policy supply q initial pc s

private abbrev Reaches (p : Checked) (q : CheckedProc) (policy : RunPolicy) (m : Memory) (stack : List Continuation)
    (ok : Nat → Slots → Prop) (ends : Finish) (pc : Nat) (s : Slots) (dest : Nat) (writes : Writes) (n : Nat) :=
  ∃ last, ends last dest ∧ Steps p policy (.next ⟨q,pc,s⟩ stack m) n (.next ⟨q,last,writeAll s writes⟩ stack m) ∧
    ok last (writeAll s writes)

private theorem compared (h : Comparison q pc i k yes no) (read : readArg s (.reg i) = .ok v)
    (typed : Typing.WellTyped p root notes) (here : At p q root notes policy supply initial pc s) :
    let dst := if v == k then yes else no
    advance p policy ⟨q,pc,s⟩ stack m = .ok (.next ⟨q,dst,s⟩ stack m) ∧
      At p q root notes policy supply initial dst s := by
  have lit : readArg s (.lit k) = .ok k := rfl
  have comm : (k == v) = (v == k) := Bool.eq_iff_iff.mpr (by rw [beq_iff_eq,beq_iff_eq];exact eq_comm)
  cases h with
  | left h =>
    have ran : runOp policy s m (.cmp .eq (.reg i) (.lit k)) = .ok ⟨v == k,s,m⟩ := by
      simp only [runOp,read,lit,bind,Except.bind,pure,Except.pure,IR.Cmp.eval]
    exact ⟨Library.advance_step h ran,Words.compare_ready typed here.1 h _,.op here.2 h ran⟩
  | right h =>
    have ran : runOp policy s m (.cmp .eq (.lit k) (.reg i)) = .ok ⟨v == k,s,m⟩ := by
      simp only [runOp,read,lit,bind,Except.bind,pure,Except.pure,IR.Cmp.eval,comm]
    exact ⟨Library.advance_step h ran,Words.compare_ready typed here.1 h _,.op here.2 h ran⟩

private theorem stores (src : Tail q ends dest pc ws budget) (typed : Typing.WellTyped p root notes)
    (here : At p q root notes policy supply initial pc s) :
    ∃ n ≤ budget, Reaches p q policy m stack (At p q root notes policy supply initial) ends pc s dest ws n := by
  induction src generalizing s with
  | done stop => exact ⟨0,Nat.zero_le _,_,stop,.refl,here⟩
  | jump h _ ih =>
    obtain ⟨n,le,_,stop,steps,done⟩ := ih ⟨here.1.next typed h .jump here.1.supplied,.jump here.2 h⟩
    exact ⟨n+1,Nat.succ_le_succ le,_,stop,.step (by simp [advance,h,pure,Except.pure]) steps,done⟩
  | @store _ _ _ _ i v _ site _ ih =>
    have put : runOp policy s m (.set i (.lit v)) = .ok ⟨true,s.set! i (some (.word v)),m⟩ := rfl
    obtain ⟨n,le,_,stop,steps,done⟩ := ih ⟨Words.write_ready (f:=.word (.lit v)) typed here.1 site,.op here.2 site put⟩
    exact ⟨n+1,Nat.succ_le_succ le,_,stop,.step (Library.advance_step site put) steps,done⟩

private theorem route (src : Route q ends plan v first pc budget) (typed : Typing.WellTyped p root notes)
    (here : At p q root notes policy supply initial pc s) (read : readArg s (.reg plan.slot) = .ok v) :
    let goal := plan.outcome v
    ∃ n ≤ budget, (first = true → 0 < n) ∧
      Reaches p q policy m stack (At p q root notes policy supply initial) ends pc s goal.1 goal.2 n := by
  induction src with
  | end_ tail =>
    obtain ⟨n,le,ran⟩ := stores (m:=m) (stack:=stack) tail typed here
    exact ⟨n,le,by simp,ran⟩
  | jump h _ ih =>
    obtain ⟨n,le,_,_,stop,steps,done⟩ := ih ⟨here.1.next typed h .jump here.1.supplied,.jump here.2 h⟩
    exact ⟨n+1,Nat.succ_le_succ le,by simp,_,stop,.step (by simp [advance,h,pure,Except.pure]) steps,done⟩
  | test h _ ih =>
    obtain ⟨go,next⟩ := compared (m:=m) (stack:=stack) h read typed here
    obtain ⟨n,le,_,_,stop,steps,done⟩ := ih next
    exact ⟨n+1,Nat.succ_le_succ le,by simp,_,stop,.step go steps,done⟩

theorem source_steps (src : Claim q pc plan ends) (typed : Typing.WellTyped p root notes)
    (ready : Ready p root notes q pc s) (hist : Provider.History p policy supply q initial pc s)
    (read : readArg s (.reg plan.slot) = .ok v) :
    let goal := plan.outcome v
    ∃ n last, 0 < n ∧ n ≤ q.code.size ∧ ends last goal.1 ∧
      Steps p policy (.next ⟨q,pc,s⟩ stack m) n (.next ⟨q,last,writeAll s goal.2⟩ stack m) ∧
      Ready p root notes q last (writeAll s goal.2) ∧ Provider.History p policy supply q initial last (writeAll s goal.2) := by
  obtain ⟨n,le,pos,last,stop,steps,done⟩ := route (m:=m) (stack:=stack) (src v) typed ⟨ready,hist⟩ read
  exact ⟨n,last,pos rfl,le,stop,steps,done⟩

end ViveProofs.Renderer.ResultTables
