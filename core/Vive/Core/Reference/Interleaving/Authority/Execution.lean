-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Path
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

theorem Ready.run {w : World}
    (initial : Ready plan id w.protocols d q t) (valid : (model id).world w.protocols)
    (ran : Schedule.run p cfg policy t w ticks = .ok (task,v)) :
    Ready plan id v.protocols d q task ∧ Trace id w.protocols (history p cfg policy t w ticks) v.protocols := by
  obtain ⟨ready,trace,_⟩ := initial.path valid (Path.stock ran)
  exact ⟨ready,trace⟩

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

theorem after_path (plan : Plan p) (member : q ∈ p.procs) {grants : Grants}
    (entry : q.decl.capabilities.entry.model = grants.entry) (memory : Memory) (args : Slots) (id : Nat) :
    let (t,w) := boot q args grants memory id
    Path p t w acts task v →
      Ready plan id v.protocols grants.territory q task ∧ Trace id grants.shared acts v.protocols ∧
        (model id).acts grants.territory grants.shared v.protocols := by
  intro ran
  obtain ⟨initial,valid⟩ := start plan q member grants entry args memory id
  exact initial.path valid ran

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
