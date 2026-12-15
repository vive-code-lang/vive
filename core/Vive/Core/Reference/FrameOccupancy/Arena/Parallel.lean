-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Action
import Vive.Core.Reference.FrameOccupancy.Arena.Access
import Vive.Core.Reference.Interleaving.Balance

namespace Vive.Core.Reference.Ownership.Arena
open Interleaving
open Hosted (total held)
open Scheduler (World Task Activation)
open FrameOccupancy.Composition (Inputs)

variable {c : Certificate src p entry}

theorem Began.start (h : Began c q args) : Forest c policy q args (Execution.start q args banks) :=
  .active h.active

private theorem received {r : Hosted.Request p a} (receipt : Hosted.Receipt driver r m host out next)
    (h : Active c policy q args a) (accounted : Hosted.Accounted driver p bond) :
    Active c policy q args (r.resume out) ∧ Unchanged m out.mem ∧
    Balance (total bond (.active a) host) m (total bond (.active (r.resume out)) next) out.mem := by
  obtain ⟨_,here,stack⟩ := h.now
  obtain ⟨_,capture,back⟩ := here.called r.site r.found r.prepared
  have ret := receipt.supplied.1 r.typed
  have frame := receipt.confined.frame
  have kept : Unchanged m out.mem := by rw [frame]; exact ⟨rfl,rfl⟩
  obtain ⟨_,saved,path⟩ := h.past
  refine ⟨⟨h.start,⟨_,back _ _ (.inr (by simp [r.native])) ret,stack⟩,
    ⟨_,saved,.native path r.site r.prepared (procedure r.found) r.native receipt.supplied⟩⟩,kept,
    Balance.lift (receipt.balanceOfCapture capture accounted) kept⟩

theorem event (step : Hosted.Event driver p cfg policy t w host u v next) (control : Hosted.Control p c.names)
    (accounted : Hosted.Accounted driver p bond) (before : Forest c policy q args t)
    (access : Needs tags w.memory t) (world : Valid p.records tags w.memory)
    (funds : total bond t host .capacity ≤ w.memory.held) :
    Forest c policy q args u ∧ Valid p.records tags v.memory ∧
      Balance (total bond t host) w.memory (total bond u next) v.memory := by
  induction step generalizing q args with
  | @ordinary _ _ _ _ _ _ st _ move =>
    obtain ⟨here,valid,used⟩ := action move control before access world (by unfold total at funds; omega)
    have h := Balance.extend used (bond st)
    exact ⟨here,valid,h⟩
  | wait r paused => exact ⟨before,world,same (fun _ => by simp [total,accounted.wait _ r _ _ _ paused])⟩
  | call reply =>
    cases before with | active worker =>
      obtain ⟨after,kept,spent⟩ := received reply worker accounted
      exact ⟨.active after,world.keep kept,spent⟩
  | left _ ih =>
    cases before with | joining entered site lf rf l r =>
      obtain ⟨changed,valid,spent⟩ := ih l access.1 world (by simp only [total,Hosted.joining] at funds ⊢; omega)
      refine ⟨.joining entered site lf rf changed r,valid,spent.1,fun a => ?_⟩
      have := spent.2 a
      simp only [total,Hosted.joining] at this ⊢
      omega
  | right _ ih =>
    cases before with | joining entered site lf rf l r =>
      obtain ⟨changed,valid,spent⟩ := ih r access.2 world (by simp only [total,Hosted.joining] at funds ⊢; omega)
      refine ⟨.joining entered site lf rf l changed,valid,spent.1,fun a => ?_⟩
      have := spent.2 a
      simp only [total,Hosted.joining] at this ⊢
      omega

/-- The only additional obligations on a concrete schedule are
    preconditions for destination operands in the live workers. -/
def Authorized (tags : Tags) (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) (t : Task) (w : World × σ) : List Nat → Prop
  | [] => True
  | tick :: rest => Needs tags w.1.memory t ∧ ∀ next world,
      Hosted.step driver p cfg policy tick w t (admit tick) = .ok (next,world) →
        Authorized tags driver p cfg policy admit next world rest

/-- Carry a property of the workers and memory along the admitted steps. -/
theorem Forest.ranWith (live : Forest c policy q args t) (control : Hosted.Control p c.names)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (store : Valid p.records tags w.memory)
    (funds : total bond t host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit t (w,host) ticks)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (last,v,after))
    (holds : Task → Memory → Prop) (initial : holds t w.memory)
    (kept : ∀ {a x from_ b y to_}, Forest c policy q args a →
      Hosted.Event driver p cfg policy a x from_ b y to_ → holds a x.memory → holds b y.memory) :
    holds last v.memory ∧ Forest c policy q args last ∧ Hosted.Trace driver p cfg policy t w host last v after ∧
      Valid p.records tags v.memory ∧ Balance (total bond t host) w.memory (total bond last after) v.memory := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨initial,live,.empty,store,same (fun _ => rfl)⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_,_⟩,step,more⟩ := Result.bind_ok ran
    have selected := live.event control answers step
    obtain ⟨advanced,valid,first⟩ := Arena.event selected control accounted live allowed.1 store (by omega)
    obtain ⟨seen,done,trace,ok,balance⟩ :=
      ih advanced valid (first.funded funds) (allowed.2 _ _ step) more (kept live selected initial)
    exact ⟨seen,done,.step selected trace,ok,first.trans balance⟩

theorem Forest.ran (live : Forest c policy q args t) (control : Hosted.Control p c.names)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (store : Valid p.records tags w.memory)
    (funds : total bond t host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit t (w,host) ticks)
    (ran : Hosted.run driver p cfg policy t (w,host) ticks admit = .ok (last,v,after)) :
    Forest c policy q args last ∧ Hosted.Trace driver p cfg policy t w host last v after ∧
      Valid p.records tags v.memory ∧ Balance (total bond t host) w.memory (total bond last after) v.memory :=
  (live.ranWith control answers accounted store funds allowed ran
    (fun _ _ => True) trivial (fun _ _ _ => trivial)).2

/-- Every admitted prefix realizes the source flow rows, including
    parked callers. Its owner and heap totals include pending values,
    every worker, and the provider account. -/
theorem Certificate.parallel (c : Certificate src p entry) (control : Hosted.Control p c.names)
    (typed : Inputs p.records c.root.decl args) (store : Valid p.records tags w.memory)
    (answers : Hosted.Respondent p c.names driver) (accounted : Hosted.Accounted driver p bond)
    (funds : Asset.capacity.frame args + bond host .capacity + pending .capacity w.memory ≤ w.memory.held)
    (allowed : Authorized tags driver p cfg policy admit (Execution.start c.root args banks) (w,host) ticks)
    (ran : Hosted.run driver p cfg policy (Execution.start c.root args banks) (w,host) ticks admit = .ok (last,v,after)) :
    Forest c policy c.root args last ∧
      Hosted.Trace driver p cfg policy (Execution.start c.root args banks) w host last v after ∧
      Valid p.records tags v.memory ∧ Balance (fun a => a.frame args + bond host a) w.memory (total bond last after) v.memory := by
  rw [←Hosted.total_start (q := c.root) (banks := banks)]
  exact (c.began typed).start.ran control answers accounted store (by rwa [Hosted.total_start]) allowed ran

def checkNeeds (tags : Tags) (m : Memory) (t : Task) : Result (PLift (Needs tags m t)) := do
  match t with
  | .active a => checkFrame tags a.frame m
  | .returned .. => return ⟨trivial⟩
  | .joining _ _ _ l r =>
    let left ← checkNeeds tags m l
    let right ← checkNeeds tags m r
    return ⟨left.down,right.down⟩

/-- Issue proof evidence while executing the actual scheduler. No
    verification is added to the normal scheduler or native worker. -/
def schedule (tags : Tags) (driver : Hosted.Driver σ) (p : Checked) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (t : Task) (w : World × σ) (ticks : List Nat)
    (admit : Nat → Activation → Bool := fun _ _ => true) :
    Result {x : Task × World × σ // Hosted.run driver p cfg policy t w ticks admit = .ok x ∧
      Authorized tags driver p cfg policy admit t w ticks} := do
  match ticks with
  | [] => return ⟨(t,w),rfl,trivial⟩
  | tick::rest =>
    let access ← checkNeeds tags w.1.memory t
    match hit : Hosted.step driver p cfg policy tick w t (admit tick) with
    | .error why => throw why
    | .ok (next,world) =>
      let after ← schedule tags driver p cfg policy next world rest admit
      return ⟨after.val, by simpa [Hosted.run,hit,bind,Except.bind] using after.property.1,
        access.down,by intro _ _ run; cases hit.symm.trans run; exact after.property.2⟩

end Vive.Core.Reference.Ownership.Arena
