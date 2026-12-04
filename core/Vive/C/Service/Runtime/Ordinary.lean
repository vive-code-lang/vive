-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Verify

/-!
# Erasing FIFO observation storage

Removing the receipt vector and receive count gives the physical
ordinary build. Its return values, pending word, output and wakeups
agree with every normal observed execution.
-/
namespace Vive.C.Service.Runtime

def Frame.erase (f : Frame) := {f with queue := {f.queue with journal := {},received := 0}}

def Outcome.erase : Outcome → Outcome
  | .waiting => .waiting
  | .returned b f => .returned b f.erase

private theorem send (run : Channel.send true f = .ok out) :
    Channel.send false f.erase = .ok out.erase := by
  rcases f with ⟨⟨b,io,v,dst,val,s,r,mem⟩,⟨tx,rx,full,pending,log,used⟩,l,p,a,c,w,ns⟩
  cases b <;> cases io <;> cases rx <;> cases full <;> try {cases run; rfl}
  all_goals cases got : log.record mem v <;>
    simp [Channel.send,Frame.erase,Outcome.erase,Frame.wake,bind,Except.bind,pure,Except.pure,got] at run ⊢ <;>
    cases run <;> rfl

private theorem recv : Channel.recv false f.erase = (Channel.recv true f).map Outcome.erase := by
  rcases f with ⟨⟨b,io,v,dst,val,s,r,mem⟩,⟨tx,rx,full,pending,log,used⟩,l,p,a,c,w,ns⟩
  cases b <;> cases io <;> cases tx <;> cases full <;> rfl

private theorem close : Channel.close f.erase = (Channel.close f).map Outcome.erase := by
  rcases f with ⟨⟨b,io,v,dst,val,s,r,mem⟩,q,l,p,a,c,w,ns⟩
  cases s <;> rfl

private theorem publish : Publication.publish f.erase = (Publication.publish f).map Outcome.erase := by
  by_cases room : f.publication.count < 7 <;> by_cases first : f.publication.count = 0 <;>
    simp [Publication.publish,Frame.erase,Outcome.erase,Frame.wake,room,first,Except.map]

private theorem acquire : Publication.acquire f.erase = (Publication.acquire f).map Outcome.erase := by
  rcases f with ⟨a,q,l,⟨c,first,z⟩,b,v,w,ns⟩
  cases first <;> rfl

theorem ordinary (run : transition true method f = .ok out) : transition false method f.erase = .ok out.erase := by
  cases method <;> simp only [transition] at *
  case send => exact send run
  case recv => rw [recv,run]; rfl
  case close => rw [close,run]; rfl
  case publish => rw [publish,run]; rfl
  case acquire => rw [acquire,run]; rfl
  all_goals cases run; rfl

theorem profiles (obs : Certificate files true) (plain : Certificate files false)
    (run : invoke files true method f = some (.ok out)) :
    invoke files false method f.erase = some (.ok out.erase) := by
  rw [obs.invoked] at run
  rw [plain.invoked,ordinary (Option.some.inj run)]

end Vive.C.Service.Runtime
