-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Provider
import Vive.Core.Reference.Interleaving.History

/-! A path is a sequence of actual scheduler steps. The environment
    can change the delivery, acknowledgment, cancellation and scheduling
    inputs at every turn. Protocol authority is independent of the
    provider's private state. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions)
variable {id : Nat} {p : Checked} {plan : Plan p}

/-- Record the commands attempted during a schedule, including operations
    whose reply is `wait`. A diagnostic ends the history. -/
def actions (cfg : RunOptions) (step : Nat → σ → Task → Result (Task × σ)) (t : Task) (w : σ) :
    List Nat → List Action
  | [] => []
  | tick :: rest => match step tick w t with
    | .error _ => []
    | .ok (task,v) => (selected cfg tick t).toList ++ actions cfg step task v rest

/-- Each store change comes from one of the recorded library primitives.
    The standard library world invariant holds between every pair of them. -/
inductive Trace (id : Nat) : Store → List Action → Store → Prop
  | empty (world : (model id).world g) : Trace id g [] g
  | step (world : (model id).world g) (act : Seen (some head) g h)
      (rest : Trace id h tail last) : Trace id g (head::tail) last

/-- Replaying just the selected primitives determines the complete store. -/
def replay (g : Store) : List Action → Option Store
  | [] => some g
  | act :: rest => match runtime.prim act.op act.held g act.event with
    | none => none
    | some .wait => replay g rest
    | some (.next _ _ h) => replay h rest

theorem Trace.replayed (trace : Trace id g acts h) : replay g acts = some h := by
  induction trace with
  | empty => rfl
  | step _ ran _ ih =>
    cases ran with
    | wait raw | next raw => simpa only [replay,raw] using ih

theorem Trace.first (trace : Trace id g acts h) : (model id).world g := by
  cases trace <;> assumption

theorem Trace.world (trace : Trace id g acts h) : (model id).world h := by
  induction trace <;> assumption

theorem Trace.prepend (trace : Trace id mid xs last) (valid : (model id).world g) (op : Seen cmd g mid) :
    Trace id g (cmd.toList ++ xs) last := by
  cases cmd with
  | none => cases op; exact trace
  | some _ => exact .step valid op trace

abbrev history (p : Checked) (cfg : RunOptions) (policy : RunPolicy) :=
  actions cfg (Scheduler.step p cfg policy)

abbrev hostedActions (driver : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy)
    (admit : Nat → Activation → Bool) :=
  actions cfg (fun tick w t => Hosted.step driver p cfg policy tick w t (admit tick))


/-- One turn of either interpreter. The label records its selected
    primitive with all inputs used by the linked libraries. -/
inductive Step (p : Checked) (task : Task) (w : World) : Option Action → Task → World → Prop
  | stock (ran : Scheduler.step p cfg policy tick w task = .ok (t,v)) :
      Step p task w (selected cfg tick task) t v
  | provider {σ : Type} {driver : Hosted.Driver σ} {host after : σ}
      (ran : Hosted.step driver p cfg policy tick (w,host) task admit = .ok (t,v,after)) :
      Step p task w (selected cfg tick task) t v

theorem Ready.advance {w : World} (state : Ready plan id w.protocols d q t cursor) (valid : (model id).world w.protocols)
    (step : Step p t w mark u v) : Move plan id d q mark w.protocols u v.protocols cursor := by
  cases step with
  | stock ran => exact state.step valid ran
  | provider ran => exact state.hosted_step valid ran

inductive Path (p : Checked) : Task → World → List Action → Task → World → Prop
  | nil : Path p t w [] t w
  | next (turn : Step p t w act u v) (rest : Path p u v marks endTask last) :
      Path p t w (act.toList ++ marks) endTask last

theorem Path.append (pre : Path p t w xs mid v) (suf : Path p mid v ys u h) :
    Path p t w (xs ++ ys) u h := by
  induction pre with
  | nil => exact suf
  | next turn _ ih => simpa only [List.append_assoc] using Path.next turn (ih suf)

theorem Path.stock (ran : Schedule.run p cfg policy t w ticks = .ok (task,v)) :
    Path p t w (history p cfg policy t w ticks) task v := by
  induction ticks generalizing t w with
  | nil => cases ran; exact .nil
  | cons tick rest ih =>
    obtain ⟨⟨_,_⟩,one,next⟩ := Result.bind_ok ran
    simp only [history,actions,one]
    exact .next (.stock one) (ih next)

theorem Path.hosted {driver : Hosted.Driver σ}
    (ran : Hosted.run driver p cfg policy t w ticks admit = .ok (task,v)) :
    Path p t w.1 (hostedActions driver p cfg policy admit t w ticks) task v.1 := by
  induction ticks generalizing t w with
  | nil => cases ran; exact .nil
  | cons tick rest ih =>
    obtain ⟨⟨_,_⟩,one,next⟩ := Result.bind_ok ran
    simp only [hostedActions,actions,one]
    exact .next (.provider one) (ih next)

private theorem compose {d g h k} (first : (model id).acts d g h) (last : (model id).acts d h k) :
    (model id).acts d g k := by
  rcases d with ⟨⟨_,ends⟩,pub,txn⟩
  refine ⟨⟨trivial, fun s e => (first.1.2 s e).trans (last.1.2 s e)⟩, ?_, ?_⟩
  · cases pub with
    | none => exact first.2.1.trans last.2.1
    | some _ =>
      exact ⟨fun i v h => last.2.1.payloads _ _ (first.2.1.payloads i v h),
             fun i v h => last.2.1.flag _ _ (first.2.1.flag i v h)⟩
  · cases txn with
    | none => exact first.2.2.trans last.2.2
    | some _ => exact fun no => (first.2.2 no).trans (last.2.2 no)

/-- Any interleaving of the two interpreters produces the recorded
    library reactions. Unpassed stores stay under their initial owner's
    authority, across both active and parked continuations. -/
theorem Ready.path {w : World} (state : Ready plan id w.protocols d q t) (valid : (model id).world w.protocols)
    (ran : Path p t w marks u v) :
    Ready plan id v.protocols d q u ∧ Trace id w.protocols marks v.protocols ∧
      (model id).acts d w.protocols v.protocols := by
  induction ran with
  | nil => exact ⟨state,.empty valid,(laws id).refl _ _⟩
  | next turn rest ih =>
    obtain ⟨mid,world,change,seen⟩ := state.advance valid turn
    obtain ⟨done_,trace,effect⟩ := ih mid world
    exact ⟨done_,trace.prepend valid seen,compose change.1 effect⟩

end Vive.Core.Reference.Interleaving.Authority
