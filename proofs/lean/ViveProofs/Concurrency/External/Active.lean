-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Request

/-! The stock machine declines exactly the prepared native invocation
    used by the hosted fallback. A probing driver identifies the
    demand without reading a provider's eventual reply. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {a : Activation} {w : World}

private theorem declines (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    ∃ msg, Scheduler.active p cfg policy a w = .error msg := by
  simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,prepared,found,native,
    Option.isSome_some,if_true,bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

private theorem uses (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prepared : prepareCall a.frame.slots xs ws = .ok (some (values,parents)))
    (found : Machine.findProc p name = .ok child) (native : child.decl.nativeLeaf = some leaf) :
    Uses p cfg policy tick admit (.active a) w ⟨child.decl,values,w.memory⟩ (resume a w xs parents y n) := by
  intro σ d host
  simp only [Hosted.step,Scheduler.visit,Hosted.select,site,Bool.false_and,Bool.false_eq_true,if_false,Request.reply]
  obtain ⟨_,stopped⟩ := declines (cfg := cfg) (policy := policy) (w := w) site prepared found native
  unfold Hosted.advance Hosted.observe
  split
  · rename_i run; cases stopped.symm.trans run
  split
  · rename_i here
    cases site.symm.trans here
    split
    · rename_i pre target
      cases prepared.symm.trans pre
      cases found.symm.trans target
      split
      · split <;> rename_i response <;> simp only [response,Except.map,applied,resume]
      · rename_i empty; rw [empty] at native; contradiction
    · rename_i impossible; exact (impossible _ _ _ prepared found).elim
  · rename_i impossible; exact (impossible _ _ _ _ _ _ site).elim

/-- A checked request determines the driver invocation for every priority. -/
theorem submits (call : Hosted.Request p a) :
    Uses p cfg policy tick admit (.active a) w ⟨call.callee.decl,call.actual,w.memory⟩
      (resume a w call.xs call.parents call.yes call.no) :=
  uses call.site call.prepared call.found call.native

private def refused (a : Activation) (admit : Activation → Bool) :=
  (a.frame.proc.code[a.frame.pc]? matches some (.step .joinStart ..)) &&
    !a.frame.proc.decl.body[a.frame.pc]!.totalFork && !admit a

variable {σ : Type} {d driver : Driver σ} {host : σ}

private theorem select_eq : Hosted.select d p cfg policy admit a (w,host) =
    if refused a admit then
      (Scheduler.active p cfg {policy with admitParallel := false} a w).map (fun (u,z) => (u,z,host))
    else Hosted.advance d p cfg policy a (w,host) := rfl

private theorem plain (h : Scheduler.active p cfg policy a w = .ok (u,z)) :
    Hosted.advance driver p cfg policy a (w,host) = .ok (u,z,host) := by
  unfold Hosted.advance Hosted.observe
  split <;> rename_i eq
  · cases h.symm.trans eq; rfl
  · cases h.symm.trans eq

private theorem recorded (enable : ¬refused a admit) (record : Hosted.Activity listen p cfg policy a w none t v req) :
    Interaction p cfg policy i admit (.active a) w t v req := by
  cases record with
  | ordinary one =>
    refine .local_ ?_
    intro σ driver host
    change Hosted.select driver p cfg policy admit a (w,host) = _
    rw [select_eq,if_neg enable]
    exact plain one
  | waiting site prep found native got =>
    cases got
    exact .call (.here site prep found native) (uses site prep found native)
  | returned _ _ _ _ bad => cases bad

theorem active (ran : Hosted.select listen p cfg policy admit a (w,none) = .ok (t,v,req)) :
    Interaction p cfg policy i admit (.active a) w t v req := by
  rw [select_eq] at ran
  by_cases no : refused a admit
  · rw [if_pos no] at ran
    cases gate : Scheduler.active p cfg {policy with admitParallel := false} a w <;> simp only [gate,Except.map] at ran
    · contradiction
    rename_i state
    obtain ⟨_,_⟩ := state
    cases ran
    apply Interaction.local_
    intro σ driver host
    change Hosted.select driver p cfg policy admit a (w,host) = _
    rw [select_eq,if_pos no,gate]
    rfl
  rw [if_neg no,Hosted.advance] at ran
  cases val : Hosted.observe listen p cfg policy a w none <;> simp only [val,Except.map] at ran
  · contradiction
  rename_i ticket
  have eq := Except.ok.inj ran
  have effect := ticket.property
  rw [eq] at effect
  exact recorded no effect

/-- A successful visit can always be observed by the listening driver.
    At a native request the listening visit suspends before publication. -/
theorem active_probe (ran : Hosted.select d p cfg policy admit a (w,host) = .ok (t,v,k)) :
    ∃ out, Hosted.select listen p cfg policy admit a (w,none) = .ok out := by
  rw [select_eq] at ran
  by_cases no : refused a admit
  · rw [if_pos no] at ran
    rw [select_eq,if_pos no]
    cases go : Scheduler.active p cfg {policy with admitParallel := false} a w
    · simp [go,Except.map] at ran
    · exact ⟨_,rfl⟩
  rw [if_neg no,Hosted.advance] at ran
  cases next : Hosted.observe d p cfg policy a w host <;> simp only [next,Except.map] at ran
  · contradiction
  rename_i ticket
  have act := ticket.property
  rw [Except.ok.inj ran] at act
  cases act with
  | ordinary move =>
    rw [select_eq,if_neg no]
    exact ⟨_,plain move⟩
  | waiting site prep found nat _ | returned site prep found nat _ =>
    change ∃ out, Hosted.step listen p cfg policy 0 (_,none) (.active _) admit = .ok out
    rw [uses site prep found nat listen none]
    exact ⟨_,rfl⟩

end ViveProofs.Concurrency.External
