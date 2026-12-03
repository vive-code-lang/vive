-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.HostStep

/-! Each physical slot has a bank. The arrays follow the same call and
    fork transfers, and each saved bank array matches its saved caller. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Activation Saved Task World)
open Machine (Continuation)

inductive AlignedStack : List Continuation → List Saved → Prop
  | nil : AlignedStack [] []
  | cons (width : k.caller.slots.size = h.banks.size) (tail : AlignedStack ks hs) :
      AlignedStack (k::ks) (h::hs)

def Aligned (a : Activation) := a.frame.slots.size = a.banks.size ∧ AlignedStack a.stack a.saved

def Widths : Task → Prop
  | .active a => Aligned a
  | .joining a _ _ l r => Aligned a ∧ Widths l ∧ Widths r
  | .returned .. => True

variable {a : Activation} {w : World}

private theorem launch (ok : Aligned a) (site : a.frame.proc.code[a.frame.pc]! = .step .joinStart y n)
    (ran : Scheduler.active p cfg policy a w = .ok (t,v)) : Widths t := by
  simp only [Scheduler.active,site] at ran
  split at ran
  · cases ran; exact ok
  · obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨gate,_,ran⟩ := Result.bind_ok ran
    obtain ⟨_,l,ran⟩ := Result.bind_ok ran
    obtain ⟨_,r,ran⟩ := Result.bind_ok ran
    obtain ⟨_,_,lt⟩ := Result.bind_ok l
    obtain ⟨_,_,rt⟩ := Result.bind_ok r
    cases lt; cases rt
    obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
    cases ran
    refine ⟨⟨(moveArgs_size _ _).trans ok.1,ok.2⟩,⟨?_,.nil⟩,⟨?_,.nil⟩⟩ <;>
      simp [Machine.frame,entrySlots,Scheduler.privateBanks,Scheduler.gather_size]

private theorem ret (ok : Aligned a) (site : a.frame.proc.code[a.frame.pc]? = some (.ret b))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Widths t := by
  have stack := ok.2
  cases ks : a.stack <;> rw [ks] at stack
  · simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,ks,pure_bind] at ran
    cases ran; trivial
  · cases saved : a.saved <;> rw [saved] at stack
    · cases stack
    · cases stack with
      | cons width tail =>
        simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,ks,saved,pure_bind] at ran
        obtain ⟨_,_,ran⟩ := Result.bind_ok ran
        cases ran
        exact ⟨by simpa only [restoreArgs_size,Scheduler.restore_size] using width,tail⟩

private theorem call (ok : Aligned a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Widths t := by
  simp only [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,pure_bind] at ran
  obtain ⟨_,enter,ran⟩ := Result.bind_ok ran
  obtain ⟨choice,prep,more⟩ := Result.bind_ok enter
  cases choice with
  | none =>
    cases more
    have ws : ws.isEmpty = false := by simpa using refusedWindow prep
    simp [ws,pure,Except.pure] at ran
    cases ran.1; exact ok
  | some pair =>
    obtain ⟨_,parents⟩ := pair
    obtain ⟨_,_,more⟩ := Result.bind_ok more
    split at more <;> try contradiction
    cases more
    simp only [List.length_cons,Nat.add_one_ne_self,beq_iff_eq,Bool.and_eq_true,and_false,if_false,pure_bind] at ran
    obtain ⟨⟨_,_⟩,_,ran⟩ := Result.bind_ok ran
    cases ran
    refine ⟨?_,.cons ((moveArgs_size _ _).trans ok.1) ok.2⟩
    simp [Machine.frame,entrySlots,Scheduler.privateBanks,Scheduler.gather_size,prepare_size prep]

private theorem primitive (ok : Aligned a) (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (raw : runOp policy a.frame.slots w.memory op = .ok out)
    (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Widths t := by
  have size := (run_size raw).trans ok.1
  cases op <;> try contradiction
  all_goals
    simp [Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,raw,
      bind,Except.bind,pure,Except.pure] at ran
    repeat' first
      | obtain ⟨rfl,_⟩ := ran
        exact ⟨by simpa only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] using size,ok.2⟩
      | cases ran
        exact ⟨by simpa only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] using size,ok.2⟩
      | cases ran; exact ok
      | split at ran

private theorem frame (ok : Aligned a) (ran : Scheduler.advanceFrame p cfg policy a w = .ok (t,v)) : Widths t := by
  have initial := ran
  unfold Scheduler.advanceFrame at ran
  dsimp only at ran
  cases allocated : Scheduler.allocation? a.frame.proc.decl a.frame.proc.code[a.frame.pc]! <;> simp only [allocated] at ran
  case' some pair =>
    obtain ⟨i,n,issue⟩ := pair
    split at ran
    · cases ran; exact ok
  all_goals
    obtain ⟨_,_,ran⟩ := Result.bind_ok ran
    obtain ⟨_,step,done⟩ := Result.bind_ok ran
    cases InstructionStep.observed step with
    | fault => cases done; trivial
    | ret site => exact ret ok site initial
    | refused site _ | call site _ _ _ => exact call ok site initial
    | jump site =>
      simp only [hit site,Scheduler.allocation?] at allocated done
      first | contradiction | (cases done; exact ok)
    | op site raw => exact primitive ok site raw initial

private theorem active (ok : Aligned a) (ran : Scheduler.active p cfg policy a w = .ok (t,v)) : Widths t := by
  have initial := ran
  unfold Scheduler.active at ran
  dsimp only at ran
  split at ran
  · cases Hosted.bank_step ran with
    | advance obs _ _ width => exact ⟨obs.size.trans (ok.1.trans width.symm),ok.2⟩
  · cases Hosted.protocol_step ran with
    | wait => exact ok
    | advance obs => exact ⟨obs.size.trans ok.1,ok.2⟩
  · cases ran; exact ok
  · exact launch ok (by assumption) initial
  · exact frame ok ran

private theorem select (ok : Aligned a) (ran : Hosted.select driver p cfg policy admit a (w,h) = .ok (t,v,n)) :
    Widths t := by
  have stock (ran : Hosted.advance driver p cfg policy a (w,h) = .ok (t,v,n)) : Widths t := by
    unfold Hosted.advance Except.map at ran
    split at ran <;> try contradiction
    rename_i pair _
    have move := pair.property
    rw [Except.ok.inj ran] at move
    cases move with
    | ordinary took => exact active ok took
    | waiting => exact ok
    | returned => exact ⟨by simpa only [Provider.resume,restoreArgs_size,moveArgs_size] using ok.1,ok.2⟩
  unfold Hosted.select at ran
  split at ran
  · split at ran
    · unfold Except.map at ran
      split at ran <;> try contradiction
      rename_i pair chose
      obtain ⟨_,_⟩ := pair
      cases ran
      exact active ok chose
    · exact stock ran
  · exact stock ran

theorem Widths.step (width : Widths t) (ran : Hosted.step driver p cfg policy tick (w,h) t admit = .ok (u,v,n)) :
    Widths u := by
  induction t generalizing tick u v n with
  | active => exact select width ran
  | returned => cases ran; trivial
  | joining a site cut left right il ir =>
    obtain ⟨ok,l,r⟩ := width
    rw [Hosted.step,Scheduler.visit.eq_def] at ran
    dsimp only at ran
    split at ran
    · cases ran; trivial
    · cases ran; trivial
    · obtain ⟨_,_,done⟩ := Result.bind_ok ran
      cases done
      exact ⟨by simpa only [restoreArgs_size,Scheduler.restore_size] using ok.1,ok.2⟩
    · split at ran
      all_goals try split at ran
      all_goals
        obtain ⟨⟨_,_,_⟩,one,done⟩ := Result.bind_ok ran
        cases done
        first | exact ⟨ok,il l one,r⟩ | exact ⟨ok,l,ir r one⟩

theorem Widths.run (width : Widths t) (ran : Hosted.run driver p cfg policy t (w,h) ticks admit = .ok (u,v,n)) :
    Widths u := by
  induction ticks generalizing t w h with
  | nil => cases ran; exact width
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,one,more⟩ := Result.bind_ok ran
    exact ih (width.step one) more

theorem Widths.focus (width : Widths t) (here : Hosted.focus path t = some a) : Aligned a := by
  induction path generalizing t with
  | nil => cases t <;> cases here; exact width
  | cons side tail ih =>
    cases t <;> cases side <;> first | contradiction | exact ih width.2.1 here | exact ih width.2.2 here

end Vive.Core.Reference.Interleaving.Runnable
