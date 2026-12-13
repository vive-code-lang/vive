-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Authority.Hosted
import Vive.Core.Reference.Interleaving.Runnable.Grants
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import Vive.Compiler.Service

/-! The service launcher binds protocol grants to a named root, checks
    both exits and starts the Reference scheduler with those grants. -/
namespace Vive.Core.Reference.Interleaving.Authority

open Scheduler (Activation Task World)
open Standard (Ctx Territory Local)

open Runtime.Service (RunOptions Grants)
variable {id : Nat} {p : Checked} {plan : Plan p}

structure Entry (p : Checked) (q : CheckedProc) (g : Grants) (name : String) : Prop where
  root : p.findProc? name = some q
  fresh : q.decl.capabilities.entry.model = g.entry
  terminal : ∀ ok, g.terminal (Typing.exits q.decl ok)
  issued : g = Runnable.grants q
  vacant : ∀ a ∈ q.decl.args, a.live = false

theorem Entry.member (entry : Entry p q g name) : q ∈ p.procs :=
  List.mem_of_find?_eq_some (by simpa only [Checked.findProc?_eq] using entry.root)

theorem Entry.slot_count (entry : Entry p q g name) : g.slots = 0 := by
  have eq := congrArg (fun t : Ctx => t.1.1.length) entry.fresh
  simpa [Grants.entry, IR.Grants.model] using eq.symm

theorem Entry.inputs (checked : Entry p q g name) :
    FrameOccupancy.Composition.Inputs p.records q.decl (Array.replicate q.decl.args.length none) := by
  refine ⟨by simp,?_,?_,?_⟩
  · intro i a got
    rw [checked.vacant a (List.mem_of_getElem? got)]
    simp [(List.getElem?_eq_some_iff.mp got).1]
  all_goals
    intro _ a got present
    rw [checked.vacant a (List.mem_of_getElem? got)] at present
    contradiction

theorem entry_spec (ran : Compiler.Service.entry p name = .ok (q,g)) : Entry p q g name := by
  unfold Compiler.Service.entry at ran
  obtain ⟨root,lookup,rest⟩ := Result.bind_ok ran
  have found : p.findProc? name = some root := by
    unfold Checked.procedure at lookup
    cases h : p.findProc? name <;> rw [h] at lookup <;> cases lookup
    rfl
  dsimp only at rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  rename_i noLive
  split at rest <;> try contradiction
  rename_i fresh
  simp only [pure_bind] at rest
  obtain ⟨_,checked,done_⟩ := Result.bind_ok rest
  cases done_
  refine ⟨found,eq_of_beq fresh,?_,rfl,by simpa using noLive⟩
  rw [List.forIn_cons] at checked
  obtain ⟨_,next,rest⟩ := Result.bind_ok checked
  dsimp only at next
  split at next <;> try contradiction
  rename_i positive
  split at next <;> cases next
  dsimp only at rest
  rw [List.forIn_cons] at rest
  obtain ⟨_,next,rest⟩ := Result.bind_ok rest
  dsimp only at next
  split at next <;> try contradiction
  rename_i negative
  intro ok
  cases ok <;> assumption

/-- The FIFO ends close and the queue drains. A granted publication has
    been read after observing its release. A granted transaction has a
    single matching receipt. The grant representation has an empty heap
    component because the data interpreter stores slots separately. -/
abbrev Retired (grants : Grants) (id : Nat) (x : Local) (g : Store) :=
  Model.Scheduler.Returned grants id [] x g

theorem Entry.retired (entry : Entry p q grants name)
    (ready : Ready plan id g grants.territory q (.returned (.returned ok slots) x banks) cursor)
    (world : (model id).world g) : Retired grants id x g := by
  have held := ready.returned
  exact Model.Scheduler.returned held.fit world (entry.terminal ok) (by simp [held.rows,System.born])

/-- Returned state of the service interpreter with the exact protocol
    store reported by the final observation. This applies to both exits. -/
theorem service_exit (plan : Plan p) (entry : Compiler.Service.entry p name = .ok (q,grants))
    (ran : Scheduler.execute p q args grants cfg policy fuel memory = .ok out)
    (ok : out.stop = .returned tag slots) : Retired grants 17 out.held out.protocols := by
  have e := entry_spec entry
  obtain ⟨_,_,_,_,_,ready,trace⟩ := executed plan e.member e.fresh ran
  rw [ok] at ready
  exact e.retired ready trace.world

/-- The command-line service report uses these checked grants and observations. -/
theorem service_report (plan : Plan p.declineAssembly) (ran : Compiler.Service.run p cfg name = .ok report) :
    ∃ (q : CheckedProc) (grants : Grants) (out : Scheduler.Outcome) (tag : Bool) (slots : Slots),
      Compiler.Service.entry p.declineAssembly name = .ok (q,grants) ∧
      (∃ policy fuel memory, Scheduler.execute p.declineAssembly q (Array.replicate q.decl.args.length none)
        grants cfg policy fuel memory = .ok out) ∧ out.stop = .returned tag slots ∧
      Retired grants 17 out.held out.protocols ∧
      report = Runtime.Service.observe grants tag
        (((Scheduler.physical slots out.banks).take q.decl.args.length,out.held.1.2),out.held.2) out.protocols := by
  unfold Compiler.Service.run at ran
  obtain ⟨⟨q,g⟩,e,go⟩ := Result.bind_ok ran
  obtain ⟨out,done_,report⟩ := Result.bind_ok go
  split at report <;> try contradiction
  rename_i tag slots ok
  exact ⟨q,g,out,tag,slots,e,⟨_,_,_,done_⟩,ok,service_exit plan e done_ ok,(Except.ok.inj report).symm⟩

end Vive.Core.Reference.Interleaving.Authority
