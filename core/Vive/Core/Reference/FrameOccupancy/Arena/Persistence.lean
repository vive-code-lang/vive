-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Recovery

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving
open Scheduler (Activation Task World)
open FrameOccupancy.Composition (Inputs)

/-- The same complete value is present at the same index after each
    actual scheduler decision, including both ends of the interval. -/
inductive Kept (x : Payload) (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) :
    Task → World × σ → List Nat → Task → World × σ → Prop where
  | here (held : x.stored w.1.memory) : Kept x driver p cfg policy admit t w [] t w
  | more (held : x.stored w.1.memory) (step : Hosted.step driver p cfg policy tick w t (admit tick) = .ok (u,s))
      (next : Kept x driver p cfg policy admit u s ticks last after) :
      Kept x driver p cfg policy admit t w (tick::ticks) last after

theorem Kept.endState (path : Kept x driver p cfg policy admit t w ticks last after) :
    Hosted.run driver p cfg policy t w ticks admit = .ok (last,after) ∧ x.stored after.1.memory := by
  induction path with
  | here h => exact ⟨rfl,h⟩
  | more _ step _ ih => rw [Hosted.run,step]; exact ih

/-- Identify a real recovery instruction in the given schedule and
    every state of its prefix since publication. -/
def Collected (x : Payload) (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) (t : Task) (w : World × σ) (ticks : List Nat) :=
  ∃ pre tick rest before prior next after, ticks = pre ++ tick :: rest ∧
    Kept x driver p cfg policy admit t w pre before prior ∧
    Hosted.step driver p cfg policy tick prior before (admit tick) = .ok (next,after) ∧
    x.collectedAt p policy before prior.1.memory next after.1.memory

variable {c : Arena.Certificate src p entry} {x : Payload}

theorem Forest.retains (h : Forest c policy q args task) (control : Hosted.Control p c.names)
    (world : Valid p.records tags w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond)
    (funds : Hosted.total bond task host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit task (w,host) ticks)
    (ran : Hosted.run driver p cfg policy task (w,host) ticks admit = .ok (last,v,after))
    (stored : x.stored w.memory) :
    Kept x driver p cfg policy admit task (w,host) ticks last (v,after) ∨
      Collected x driver p cfg policy admit task (w,host) ticks := by
  induction ticks generalizing w host task with
  | nil => cases ran; exact .inl (.here stored)
  | cons tick tail ih =>
    obtain ⟨⟨middle,u,state⟩,step,more⟩ := Result.bind_ok ran
    have entered := h.event control answers step
    rcases Payload.event entered h allowed.1 world stored with stay|take
    · obtain ⟨next,valid,balance⟩ := Arena.event entered control accounted h allowed.1 world (by omega)
      rcases ih next valid (balance.funded funds) (allowed.2 _ _ step) more stay with rest|recovered
      · exact .inl (.more stored step rest)
      obtain ⟨pre,i,rest,_,_,_,_,eq,kept,arrive,receipt⟩ := recovered
      exact .inr ⟨tick::pre,i,rest,_,_,_,_,by simp [eq],.more stored step kept,arrive,receipt⟩
    · exact .inr ⟨[],tick,tail,_,_,_,_,rfl,.here stored,step,take⟩

private theorem continueWith (past : Hosted.run driver p cfg policy task w ticks admit = .ok (u,mid)) (more : List Nat) :
    Hosted.run driver p cfg policy task w (ticks ++ more) admit = Hosted.run driver p cfg policy u mid more admit ∧
      (Authorized tags driver p cfg policy admit task w (ticks ++ more) → Authorized tags driver p cfg policy admit u mid more) := by
  induction ticks generalizing task w with
  | nil => cases past; exact ⟨rfl,id⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_⟩,step,tail⟩ := Result.bind_ok past
    obtain ⟨same,access⟩ := ih tail
    exact ⟨by rw [List.cons_append,Hosted.run,step]; exact same,fun h => access (h.2 _ _ step)⟩

namespace Linear

/-- With a scoped source certificate, arbitrary interleavings need
    no separate reservation evidence to preserve pending values. -/
theorem Certificate.retains (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (past : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) pre admit = .ok (t,v,state))
    (stored : x.stored v.memory)
    (rest : Hosted.run driver p cfg policy t (v,state) ticks admit = .ok (last,after,next)) :
    Kept x driver p cfg policy admit t (v,state) ticks last (after,next) ∨
    Collected x driver p cfg policy admit t (v,state) ticks := by
  obtain ⟨here,_,_,world,balance⟩ := law.parallel typed empty_ answers accounted funds past
  have held := balance.funded (by simpa [empty_.noPending] using funds)
  obtain ⟨same,tail⟩ := continueWith (tags := fun _ => law.ty) past ticks
  have rights := (law.authorized typed empty_ answers accounted funds (same.trans rest)).1
  exact here.retains law.control world answers accounted held (tail rights) rest stored

theorem Certificate.collected (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (past : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) pre admit = .ok (t,v,state))
    (stored : x.stored v.memory)
    (rest : Hosted.run driver p cfg policy t (v,state) ticks admit = .ok (.returned stop held bs,after,next)) :
    Collected x driver p cfg policy admit t (v,state) ticks := by
  rcases law.retains typed empty_ answers accounted funds past stored rest with remains|recovered
  · have all := (continueWith (tags := fun _ => law.ty) past ticks).1.trans rest
    have closed := (law.returned typed empty_ answers accounted funds all).1
    obtain ⟨_,hit,_⟩ := remains.endState.2
    rw [closed x.id] at hit
    contradiction
  · exact recovered

/-- Every selected fill in a completed run reaches the matching
    recovery unchanged, even if the procedure returns refusal. -/
theorem Certificate.delivers (law : Certificate c) (typed : Inputs p.records c.root.decl args)
    (empty_ : Closed w.memory) (answers : Hosted.Respondent p c.names driver)
    (accounted : Hosted.Accounted driver p bond) (funds : Asset.capacity.frame args + bond host .capacity ≤ w.memory.held)
    (past : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) pre admit = .ok (t,v,state))
    (step : Hosted.step driver p cfg policy tick (v,state) t (admit tick) = .ok (u,n,host'))
    (fill : x.filledAt p policy t v.memory u n.memory)
    (rest : Hosted.run driver p cfg policy u (n,host') ticks admit = .ok (.returned stop held bs,after,next)) :
    Collected x driver p cfg policy admit u (n,host') ticks := by
  have stored := law.published typed empty_ answers accounted funds past fill
  have all := (continueWith (tags := fun _ => law.ty) past [tick]).1
  rw [Hosted.run,step] at all
  exact law.collected typed empty_ answers accounted funds all stored rest

end Linear
end Vive.Core.Reference.Ownership.Arena
