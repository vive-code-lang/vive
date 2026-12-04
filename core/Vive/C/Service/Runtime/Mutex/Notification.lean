-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Mutex.Rules
import Vive.C.Service.Runtime.Publication.State

/-!
# Notification at a monitor update

A channel update broadcasts on its condition variable. A first
publication signals its condition variable. Each event records
the exact wakeup issued inside the lock.
-/
namespace Vive.C.Service.Runtime.Mutex

def WakeOf : Monitor → Wake
  | .channel => ⟨.channel,true⟩
  | .publication => ⟨.publication,false⟩

def Signalled (m : Monitor) (f z : Frame) := z.wakes = f.wakes ++ [WakeOf m]

def Notified (mon : Monitor) (e : Event) :=
  ∃ b z, e.answer = .ok (.returned b z) ∧ Signalled mon e.call.input z

def Unchanged : (mon : Monitor) → Memory mon → Memory mon → Prop
  | .channel,s,t => s = t
  | .publication,s,t => s.first = t.first

theorem Unchanged.refl (m) (s : Memory m) : Unchanged m s s := by cases m <;> rfl
theorem Unchanged.trans (h : Unchanged m s t) (more : Unchanged m t u) : Unchanged m s u := by
  cases m <;> exact Eq.trans h more

private theorem send (hit : Channel.send mode f = .ok (.returned b z)) :
    f.queue = z.queue ∨ Signalled .channel f z := by
  unfold Channel.send at hit
  dsimp only at hit
  split at hit
  · cases hit
  split at hit
  · cases hit; exact .inl rfl
  cases mode
  · cases hit; exact .inr rfl
  cases journal : f.queue.journal.record f.args.alloc f.args.word <;>
    simp only [if_true,journal,bind,Except.bind,pure,Except.pure] at hit
  · contradiction
  cases hit
  exact .inr rfl

private theorem recv (hit : Channel.recv mode f = .ok (.returned b z)) :
    f.queue = z.queue ∨ Signalled .channel f z := by
  unfold Channel.recv at hit
  dsimp only at hit
  split at hit
  · cases hit
  split at hit
  · cases hit; exact .inl rfl
  cases hit
  exact .inr rfl

private theorem channel (method : guarded .channel op) (hit : transition mode op f = .ok (.returned b z)) :
    f.queue = z.queue ∨ Signalled .channel f z := by
  rcases method with rfl | rfl | rfl
  · exact send hit
  · exact recv hit
  · cases hit; exact .inr rfl

private theorem publication (method : guarded .publication op) (hit : transition mode op f = .ok (.returned b z)) :
    f.publication.first = z.publication.first ∨ Signalled .publication f z := by
  rcases method with rfl | rfl
  · rcases Publication.publishing hit with ⟨_,_,same,_⟩ | ⟨_,_,_,status⟩
    · rw [same]; exact .inl rfl
    split at status
    · exact .inr status.2
    · exact .inl status.1.symm
  · obtain ⟨_,_,rfl,_⟩ := Publication.acquired hit
    exact .inl rfl

theorem Event.wakes (cert : Certificate files mode) (ok : Event.valid e files mode m) :
    Unchanged m (e.before m) (e.after m) ∨ Notified m e := by
  obtain ⟨which,run⟩ := e.rule cert ok
  cases status : e.answer with
  | error => simp only [Event.after,status]; exact .inl (Unchanged.refl _ _)
  | ok out =>
    cases out with
    | waiting => simp only [Event.after,status]; exact .inl (Unchanged.refl _ _)
    | returned b z =>
      rw [status] at run
      have yes : Unchanged m (e.before m) (read m z) ∨ Signalled m e.call.input z := by
        cases m
        · exact channel which run
        · exact publication which run
      cases yes with
      | inl same => simp only [Event.after,status]; exact .inl same
      | inr wake => exact .inr ⟨b,z,status,wake⟩

theorem History.wakes (cert : Certificate files mode) (run : History files mode m s es t) :
    Unchanged m s t ∨ ∃ e ∈ es, Notified m e := by
  induction run with
  | nil => exact .inl (Unchanged.refl _ _)
  | cons valid start _ ih =>
    rw [←start]
    rcases Event.wakes cert valid with prior | changed
    · rcases ih with next | ⟨e,mem,notice⟩
      · exact .inl (prior.trans next)
      · exact .inr ⟨e,.tail _ mem,notice⟩
    · exact .inr ⟨_,.head _,changed⟩

end Vive.C.Service.Runtime.Mutex
