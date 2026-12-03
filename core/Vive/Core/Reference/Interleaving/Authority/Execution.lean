-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Visit
import Vive.Core.Reference.Interleaving.Authority.Runnable
import Vive.Core.Reference.Interleaving.Execute

/-! The protection and history of the complete protocol store during
    actual scheduled execution. Successful prefixes can stop while a
    worker is blocked or a caller is suspended. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions Grants)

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

theorem Ready.run {w : World}
    (initial : Ready plan id w.protocols d q t) (valid : (model id).world w.protocols)
    (ran : Schedule.run p cfg policy t w ticks = .ok (task,v)) :
    Ready plan id v.protocols d q task ∧ Trace id w.protocols (history p cfg policy t w ticks) v.protocols := by
  induction ticks generalizing t w with
  | nil => cases ran; exact ⟨initial,.empty valid⟩
  | cons tick rest ih =>
    obtain ⟨⟨_,_⟩,one,next⟩ := Result.bind_ok ran
    obtain ⟨mid,world,_,seen⟩ := initial.step valid one
    obtain ⟨ready,trace⟩ := ih mid world next
    simp only [history,actions,one]
    exact ⟨ready,trace.prepend valid seen⟩

/-- Initialize precisely the task and world passed to the executable loop.
    The root declaration determines the fresh protocol grants. -/
def boot (q : CheckedProc) (args : Slots) (grants : Grants) (memory : Memory) (id : Nat) : Task × World :=
  let (banks,start) := Scheduler.privateBanks {protocols := grants.shared,memory}
    (System.initial args.size).toArray q.decl.locals.length
  (.active {frame := Machine.frame q args,held := grants.initial id,banks},start)

theorem start (plan : Plan p) (q : CheckedProc) (member : q ∈ p.procs)
    (grants : Grants) (entry : q.decl.capabilities.entry.model = grants.entry)
    (args : Slots) (memory : Memory) (id : Nat) :
    let (t,w) := boot q args grants memory id
    Ready plan id w.protocols grants.territory q t ∧ (model id).world w.protocols :=
  ⟨.initial member grants entry, Model.Scheduler.validWorld grants id⟩

theorem after_schedule (plan : Plan p) (member : q ∈ p.procs) {grants : Grants}
    (entry : q.decl.capabilities.entry.model = grants.entry) (memory : Memory) (args : Slots) (id : Nat) :
    let (t,w) := boot q args grants memory id
    Schedule.run p cfg policy t w ticks = .ok (task,v) →
      Ready plan id v.protocols grants.territory q task ∧
        Trace id grants.shared (history p cfg policy t w ticks) v.protocols := by
  intro ran
  obtain ⟨initial,valid⟩ := start plan q member grants entry args memory id
  exact initial.run valid ran

/-- The closed runner reports the same protocol store and terminal grants
    as a finite prefix of the checked scheduler. -/
theorem executed (plan : Plan p) (member : q ∈ p.procs) {grants : Grants}
    (entry : q.decl.capabilities.entry.model = grants.entry)
    (done : Scheduler.execute p q args grants cfg policy fuel memory = .ok out) :
    let (t,w) := boot q args grants memory 17
    ∃ ticks banks v, Schedule.run p cfg policy t w ticks = .ok (.returned out.stop out.held banks,v) ∧
      v.protocols = out.protocols ∧ Ready plan 17 out.protocols grants.territory q (.returned out.stop out.held banks) ∧
      Trace 17 grants.shared (history p cfg policy t w ticks) out.protocols := by
  obtain ⟨ticks,banks,v,ran,_,store⟩ := Schedule.executed_state done
  obtain ⟨ready,trace⟩ := after_schedule plan member entry memory args 17 ran
  exact ⟨ticks,banks,v,ran,store,store ▸ ready,store ▸ trace⟩

end Vive.Core.Reference.Interleaving.Authority
