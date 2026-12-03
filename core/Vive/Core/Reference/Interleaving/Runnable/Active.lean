-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Host
import Vive.Core.Reference.Interleaving.Runnable.Grants

/-! Separate the next active instruction's data and authority requirements.
    The host can reply or suspend at a prepared foreign call. -/
namespace Vive.Core.Reference.Interleaving.Runnable
open Scheduler (Activation World)

inductive Data (p : Checked) (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (a : Activation) (w : World)
    (driver : Hosted.Driver σ) (host : σ) : Instr → Prop
  | fork (gate : Parallel.site a.frame.proc a.frame.pc = .ok site)
      (left : Machine.findProc p site.left.name = .ok l) (right : Machine.findProc p site.right.name = .ok r) :
      Data p cfg policy a w driver host (.step .joinStart y n)
  | call (found : Machine.findProc p name = .ok f) (valid : (prepareCall a.frame.slots xs ws).isOk)
      (reply : ∀ actual parents, prepareCall a.frame.slots xs ws = .ok (some (actual,parents)) →
        f.decl.nativeLeaf.isSome → (driver f.decl actual w.memory host).isOk) :
      Data p cfg policy a w driver host (.step (.call name ts xs ws) y n)
  | protocol (arg : ∀ b i, op = .sendWord b i → (readArg a.frame.slots (.reg i)).isOk) :
      Data p cfg policy a w driver host (.step (.protocol op) y n)
  | bank (safe : (Scheduler.runBank cfg a w op y n).isOk) : Data p cfg policy a w driver host (.step (.bank op) y n)
  | choice : Data p cfg policy a w driver host (.step .choice y n)
  | primitive (plain : op ≠ .joinStart) (ran : runOp policy a.frame.slots w.memory op = .ok out) :
      Data p cfg policy a w driver host (.step op y n)
  | ret : Data p cfg policy a w driver host (.ret b)
  | jump : Data p cfg policy a w driver host (.jump y)
  | fault : Data p cfg policy a w driver host .fault

variable {a : Activation} {w : World}

private theorem returned (auth : ActiveGrants p cfg w a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.ret ok)) :
    (Scheduler.active p cfg policy a w).isOk := by
  cases stack : a.stack with
  | nil => simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,stack]; rfl
  | cons head rest =>
    obtain ⟨saved,_,save,join⟩ := auth.ret site (by simp [stack])
    obtain ⟨_,merge⟩ := result join
    simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site,stack,
      save,merge,bind,Except.bind,pure,Except.pure]
    rfl

private theorem call (auth : ActiveGrants p cfg w a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (found : Machine.findProc p name = .ok f) (plain : f.decl.nativeLeaf.isSome = false)
    (prep : prepareCall a.frame.slots xs ws = .ok (some (actual,parents))) :
    (Scheduler.active p cfg policy a w).isOk := by
  obtain ⟨⟨_,_⟩,cut⟩ := result (auth.call site prep found plain)
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,prep,found,plain,cut,
    Machine.frame,bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]

private theorem refused (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prep : prepareCall a.frame.slots xs ws = .ok none) :
    (Scheduler.active p cfg policy a w).isOk := by
  have nonempty : ws.isEmpty = false := by simpa using refusedWindow prep
  simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,prep,nonempty,
    bind,Except.bind,pure,Except.pure,Except.isOk,Except.toBool]

private theorem fork (auth : ActiveGrants p cfg w a)
    (site : a.frame.proc.code[a.frame.pc]? = some (.step .joinStart y n))
    (gate : Parallel.site a.frame.proc a.frame.pc = .ok k)
    (lf : Machine.findProc p k.left.name = .ok l) (rf : Machine.findProc p k.right.name = .ok r) :
    (Scheduler.active p cfg policy a w).isOk := by
  obtain ⟨⟨_,_⟩,cut⟩ := result (auth.fork gate lf rf)
  simp only [Scheduler.active,hit site,gate,lf,rf,Machine.frame,cut,bind,Except.bind,pure,Except.pure]
  split <;> rfl

private theorem primitive (site : a.frame.proc.code[a.frame.pc]? = some (.step op y n))
    (plain : op ≠ .joinStart) (ran : runOp policy a.frame.slots w.memory op = .ok out) :
    (Scheduler.active p cfg policy a w).isOk := by
  cases op <;> try contradiction
  all_goals
    simp [Scheduler.active,Scheduler.advanceFrame,hit site,Machine.advance,site,ran,
      bind,Except.bind,pure,Except.pure]
  all_goals repeat' first | rfl | split

private theorem ordinary (ok : (Scheduler.active p cfg policy a w).isOk) :
    (Hosted.advance driver p cfg policy a (w,host)).isOk := by
  unfold Hosted.advance Hosted.observe
  split
  · rfl
  · rename_i err; rw [err] at ok; contradiction

private theorem external_ (site : a.frame.proc.code[a.frame.pc]? = some (.step (.call name ts xs ws) y n))
    (prep : prepareCall a.frame.slots xs ws = .ok (some (actual,parents)))
    (target : Machine.findProc p name = .ok f) (native : f.decl.nativeLeaf.isSome)
    (reply : (driver f.decl actual w.memory host).isOk) :
    (Hosted.advance driver p cfg policy a (w,host)).isOk := by
  unfold Hosted.advance Hosted.observe
  split
  · rfl
  · split
    · rename_i here
      cases site.symm.trans here
      split
      · rename_i got leaf
        cases prep.symm.trans got
        cases target.symm.trans leaf
        split
        · split
          · rename_i failed; rw [failed] at reply; contradiction
          · rfl
          · rfl
        · rename_i empty; rw [empty] at native; contradiction
      · rename_i impossible
        exact (impossible _ _ _ prep target).elim
    · rename_i impossible
      exact (impossible _ _ _ _ _ _ site).elim

private theorem advance (auth : ActiveGrants p cfg w a)
    (site : a.frame.proc.code[a.frame.pc]? = some instr)
    (has : Data p cfg policy a w driver host instr) :
    (Hosted.advance driver p cfg policy a (w,host)).isOk := by
  cases has with
  | ret => exact ordinary (returned auth site)
  | jump | fault =>
    apply ordinary
    simp only [Scheduler.active,Scheduler.advanceFrame,hit site,Scheduler.allocation?,Machine.advance,site]
    rfl
  | fork read left right => exact ordinary (fork auth site read left right)
  | @call _ f _ _ _ _ _ found valid reply =>
    obtain ⟨choice,prep⟩ := result valid
    cases choice with
    | none => exact ordinary (refused site prep)
    | some pair =>
      obtain ⟨args,parents⟩ := pair
      cases native : f.decl.nativeLeaf.isSome with
      | false => exact ordinary (call auth site found native prep)
      | true => exact external_ site prep found native (reply args parents prep native)
  | protocol arg =>
    apply ordinary
    simpa only [Scheduler.active,hit site] using auth.protocol site arg
  | bank safe =>
    apply ordinary
    simpa only [Scheduler.active,hit site] using safe
  | choice =>
    apply ordinary
    rw [Scheduler.active,hit site]; rfl
  | primitive plain ran => exact ordinary (primitive site plain ran)

theorem select (auth : ActiveGrants p cfg w a)
    (site : a.frame.proc.code[a.frame.pc]? = some instr)
    (has : Data p cfg policy a w driver host instr) :
    (Hosted.select driver p cfg policy allow a (w,host)).isOk := by
  unfold Hosted.select
  split
  · rename_i y n gate
    split
    · rename_i deny
      simp only [Bool.true_and,Bool.and_eq_true,Bool.not_eq_true'] at deny
      simp only [Scheduler.active,hit gate,deny.1]
      rfl
    · exact advance auth site has
  · exact advance auth site has

end Vive.Core.Reference.Interleaving.Runnable
