-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.BankLifetime.Certificate
import Vive.Core.Reference.Interleaving.UnwindProof

namespace Vive.Core.Reference.BankLifetime
namespace Linked.Typed
open Interleaving.Hosted (Driver run Visits Respondent Stored)
open Interleaving.Runnable (boot)
open Scheduler (World Activation Task)
open FrameOccupancy.Composition (Inputs)

/-- Type evidence allows a storage extraction into a slot whose
    declared layout rules out a direct array owner. -/
def rule (p : Checked) : Classifier := fun q op => defaultRule q op || onlyValues p q op

abbrev Plan (p : Checked) (name : String) := Certificate p name (rule p)

def shaped (p : Checked) (a : Activation) := Stored p a.frame.proc a.frame.slots

theorem visit (h : Visits src p names policy f args t) : Each (shaped p) t := by
  induction h with
  | done => trivial
  | active current =>
    obtain ⟨_,_,_,_,_,values⟩ := current.site.typed
    exact fun _ _ seen => values.typedSlot seen
  | joining _ _ _ _ _ _ il ir => exact ⟨il,ir⟩

private theorem permits (plan : Covered p (rule p)) :
    Inspected p (rule p) (shaped p) World.nextBank (Scheduler.active p cfg policy) := by
  intro _ a w t z active ran types
  apply active.inspect plan ran
  intro op y n site local_
  rcases Bool.or_eq_true_iff.mp local_ with raw|typed
  · apply step_direct _ site ran
    rw [active.size]; exact raw
  · exact step_targets typed site ran (fun _ eq => by cases eq; exact types)

def Available (p : Checked) (driver : Driver σ) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) (t : Task) (w : World) (host : σ) :=
  ∀ {ticks u z next}, run driver p cfg policy t (w,host) ticks admit = .ok (u,z,next) → Each (shaped p) u

theorem after (prior : Available p driver cfg policy admit t w host)
    (selected : Interleaving.Hosted.step driver p cfg policy tick (w,host) t (admit tick) = .ok (u,z,next)) :
    Available p driver cfg policy admit u z next := by
  intro ticks _ _ _ ran
  apply prior (ticks := tick::ticks)
  rw [run,selected]
  exact ran

structure Recorded (p : Checked) (args : Slots) (driver : Driver σ) (cfg : Runtime.Service.RunOptions)
    (policy : RunPolicy) (admit : Nat → Activation → Bool) (t : Task) (w : World) (host : σ) : Prop where
  banks : Tracked p args t w (rule p)
  driverOk : Compatible p driver
  valid : Available p driver cfg policy admit t w host

variable {p : Checked} {args : Slots} {driver : Driver σ}

private theorem initial (plan : Plan p name) (found : p.findProc? name = some q) (size : args.size = q.decl.args.length) :
    Tracked p args (boot q args mem).1 (boot q args mem).2 (rule p) := by
  cases Option.some.inj (found.symm.trans plan.found)
  exact plan.initial size

theorem Available.ordinary (scope : Interleaving.Hosted.Certificate src p name)
    (typed : Inputs p.records scope.proc.decl args) (replies : Respondent p scope.frame.names driver) :
    Available p driver cfg policy admit (boot scope.proc args m).1 (boot scope.proc args m).2 host := by
  intro _ _ _ _ ran
  exact visit ((Interleaving.Hosted.prefixes (c := scope) typed replies ran).1.visits scope.control)

theorem Available.unwind (scope : Interleaving.Hosted.Unwind src p name)
    (typed : Inputs p.records scope.proc.decl args) (replies : Respondent p scope.frame.names driver) :
    Available p driver cfg policy admit (boot scope.proc args m).1 (boot scope.proc args m).2 host := by
  intro _ _ _ _ ran
  rcases (scope.prefixes typed replies ran).outcome with ⟨here,_⟩ | ⟨_,_,_,_,done⟩
  · exact visit (here.visits scope.control)
  · cases done; trivial

theorem ordinary (plan : Plan p name) (scope : Interleaving.Hosted.Certificate src p name)
    (typed : Inputs p.records scope.proc.decl args) (replies : Respondent p scope.frame.names driver)
    (ok : Compatible p driver) :
    Recorded p args driver cfg policy admit (boot scope.proc args m).1 (boot scope.proc args m).2 host :=
  ⟨initial plan scope.resolved typed.arity,ok,Available.ordinary scope typed replies⟩

theorem unwind (plan : Plan p name) (scope : Interleaving.Hosted.Unwind src p name)
    (typed : Inputs p.records scope.proc.decl args) (replies : Respondent p scope.frame.names driver)
    (ok : Compatible p driver) :
    Recorded p args driver cfg policy admit (boot scope.proc args m).1 (boot scope.proc args m).2 host :=
  ⟨initial plan scope.resolved typed.arity,ok,Available.unwind scope typed replies⟩

theorem Recorded.schedule (h : Recorded p args driver cfg policy admit t w host)
    (ran : run driver p cfg policy t (w,host) ticks admit = .ok (u,z,next)) :
    Recorded p args driver cfg policy admit u z next ∧ Transition t w u z := by
  induction ticks generalizing t w host with
  | nil => cases ran; exact ⟨h,.same _ _⟩
  | cons tick rest ih =>
    obtain ⟨⟨mid,v,h₁⟩,step,done⟩ := Result.bind_ok ran
    have next_ : Available p driver cfg policy admit mid v h₁ := after h.valid step
    have handler : Inspected p (rule p) (shaped p) (fun wh : World × σ => wh.1.nextBank)
        (Interleaving.Hosted.select driver p cfg policy (admit tick)) := selectWhen (policy := policy) (cfg := cfg) (launch := admit tick) (fun _ => permits h.banks.plan) h.driverOk
    obtain ⟨here,part⟩ := h.banks.control.visitWhen handler step (next_ (ticks := []) rfl)
    obtain ⟨last,tail⟩ := ih ⟨h.banks.then here part,h.driverOk,next_⟩ done
    exact ⟨last,part.trans tail⟩

theorem Recorded.observations (h : Recorded p args driver cfg policy admit t w host)
    (first : (positions t).Holds key realm token xs)
    (before : run driver p cfg policy t (w,host) ticks admit = .ok (mid,m,middle))
    (later : run driver p cfg policy mid (m,middle) tail admit = .ok (u,z,next))
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys ∨ ImportedZero args (positions t) (positions u) key token xs := by
  obtain ⟨now,part⟩ := h.schedule before
  exact h.banks.interval first part (now.schedule later).2 last

theorem Recorded.continuous (h : Recorded p args driver cfg policy admit t w host) (ready : Ready args)
    (first : (positions t).Holds key realm token xs)
    (before : run driver p cfg policy t (w,host) ticks admit = .ok (mid,m,middle))
    (later : run driver p cfg policy mid (m,middle) tail admit = .ok (u,z,next))
    (last : (positions u).Holds key realm other ys) :
    Continuous (positions mid) key realm token other xs ys := by
  rcases h.observations first before later last with kept|⟨_,⟨_,input,_⟩,_⟩
  · exact kept
  · exact (ready.vacant input).elim

end Linked.Typed

end Vive.Core.Reference.BankLifetime
