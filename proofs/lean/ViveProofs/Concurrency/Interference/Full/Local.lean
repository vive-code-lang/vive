-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.ActiveStep
import Vive.Core.Reference.Interleaving.CallStep
import ViveProofs.Concurrency.Interference.Reads
import ViveProofs.Concurrency.Interference.Full.Visit
import Vive.Core.Reference.Interleaving.Bridge.Arms

/-! A local instruction can change its frame, saved continuations
    and private bank rows. Its next task is independent of the
    world, including the allocation table and protocol state. -/
namespace ViveProofs.Concurrency.Interference.Full
open Vive.Core Reference
open Scheduler (Task Activation World)
open Confluence (thread)

def Free (h : Handler σ) (a : Activation) :=
  ∀ {w u z}, h a w = .ok (u,z) → ∀ v, h a v = .ok (u,v)

theorem Commutes.symm (ok : Commutes f a b m) : Commutes f b a m := by
  intro _ _ _ _ left right
  obtain ⟨w,r,l⟩ := ok right left
  exact ⟨w,l,r⟩

theorem Free.commutes (quiet : Free f a) : Commutes f a b m := by
  intro _ _ _ _ left right
  cases left.symm.trans (quiet left m)
  exact ⟨_,right,quiet left _⟩

export Vive.Core.Reference.Interleaving.Bridge.Arms (direct localOnly)

private theorem frame {a : Activation} (ok : direct ins) (pc : a.frame.proc.code[a.frame.pc]? = some ins) :
    Free (Scheduler.advanceFrame p cfg policy) a := by
  intro w u z ran other
  have sel := Interleaving.hit pc
  cases ins with
  | fault => contradiction
  | ret =>
    cases Interleaving.frame_return pc ran with
    | returned root => exact Interleaving.ReturnStep.runs pc (.returned root)
    | resumed ks saved joined => exact Interleaving.ReturnStep.runs pc (.resumed ks saved joined)
  | jump =>
    simp only [Scheduler.advanceFrame,sel,Scheduler.allocation?,Machine.advance,pc,pure_bind] at ran ⊢
    cases ran
    rfl
  | step op y n =>
    have valid : Confluence.basic (.step op y n) ∧ frameOnly (.step op y n) ∧
        Scheduler.allocation? a.frame.proc.decl (.step op y n) = none := by
      cases op <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
    obtain ⟨h,plain,free⟩ := valid
    obtain ⟨result_,move,_⟩ := Confluence.framed (by rw [sel]; exact free) ran
    have none_ : (thread a).write = none := (localWrites (a := thread a) (by simpa [accepts,thread,pc] using plain)).2
    have fixed (m) : Machine.advance p policy a.frame a.stack m = .ok (Confluence.replace m result_) := by
      have next := Confluence.lifted (by rw [pc]; exact h) move m
      change Machine.advance _ _ _ _ _ = .ok (Confluence.replace (Confluence.apply m (thread a).write) result_) at next
      rw [none_] at next
      exact next
    rw [Scheduler.advanceFrame,sel,free,fixed] at ran ⊢
    cases result_ <;> dsimp only [Confluence.replace,bind,Except.bind,pure,Except.pure] at ran ⊢
    · cases ran; rfl
    · cases op <;> first | contradiction | (cases ran; rfl)

theorem free {a : Activation} (ok : accepts (thread a) (fun _ => localOnly)) : Free (Scheduler.active p cfg policy) a := by
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [accepts,thread,pc,Option.any] at ok
  · contradiction
  rename_i ins
  intro w u z ran other
  cases Interleaving.active_step ran with
  | bank gate _ | protocol gate _ | fork gate _ =>
    cases (Interleaving.hit pc).symm.trans gate
    contradiction
  | choice gate => simp only [Scheduler.active,gate]; rfl
  | frame step plain =>
    rw [Interleaving.active_plain plain]
    rw [Interleaving.hit pc] at plain
    have valid : direct ins := by
      cases ins <;> try exact ok
      case step op _ _ => cases op <;> first | exact ok | contradiction
    exact frame valid pc step other

end ViveProofs.Concurrency.Interference.Full
