-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Budget
import Vive.Core.Reference.Interleaving.Authority.Service

/-! Combine physical operands, protocol authority, scheduler progress
    and a decreasing control budget. The service entry itself supplies
    the vacant frame on which the executable theorem is instantiated. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Runtime.Service (RunOptions)

def Completion (p : Checked) (q : CheckedProc) (bound : Nat) :=
  ∀ (cfg : RunOptions) (policy : RunPolicy) (args : Slots) (mem : Memory) (fuel : Nat),
    FrameOccupancy.Composition.Inputs p.records q.decl args → bound ≤ fuel →
    ∃ out, Scheduler.execute p q args (Runnable.grants q) cfg policy fuel mem = .ok out ∧
      ∃ tag slots, out.stop = .returned tag slots ∧ FrameOccupancy.Composition.Outputs p.records q.decl args tag slots

variable {p : Checked} {q : CheckedProc}

theorem Budget.complete {scope : Hosted.Certificate src p name} {c : Covered p scope.proc}
    (budget : Budget c) (ok : Runnable.Certificate src p scope.proc scope.frame.names)
    (local_ : p.procs.all (·.decl.nativeLeaf.isNone)) : Completion p scope.proc budget.fuel := by
  intro cfg policy args mem fuel typed enough
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := Hosted.closed) (names := scope.frame.names) local_
  have progress := Runnable.ordinary (mem := mem) (cfg := cfg) (policy := policy) (host := ())
    (admit := fun _ _ => true) scope ok typed answers accepts
  obtain ⟨out,ran⟩ := budget.execute ok progress enough
  obtain ⟨stop,held,banks,w,run,report⟩ := Schedule.executed_iff.mp ran
  have active := (Hosted.prefixes (c := scope) typed answers (Hosted.ordinarySchedule (host := ()) run)).1
  obtain ⟨tag,slots,exit,stored⟩ := active.returned
  exact ⟨out,ran,tag,slots,by rw [report]; exact exit,stored⟩

/-- Each returned bound is certified for all declared inputs. -/
def bound? (src : Program) (p : Checked) (name : String) (q : CheckedProc) (resolved : p.findProc? name = some q)
    (permits : Authority.Plan p) (paths : Covered p q) : Option {n // Completion p q n} := do
  if local_ : p.procs.all (·.decl.nativeLeaf.isNone) then
    let budget ← paths.budget?
    let scope ← (Hosted.certify src p name).toOption
    let plan ← (Runnable.certify src p name scope.proc scope.frame.names scope.resolved permits).toOption
    return ⟨budget.fuel,by
      cases Option.some.inj (resolved.symm.trans scope.resolved)
      exact budget.complete plan local_⟩
  none

private theorem prepare (taken : Compiler.Service.entry p = .ok (q,g)) : g = Runnable.grants q ∧
    FrameOccupancy.Composition.Inputs p.records q.decl (Array.replicate q.decl.args.length none) := by
  unfold Compiler.Service.entry at taken
  obtain ⟨proc,_,rest⟩ := Result.bind_ok taken
  dsimp only at rest
  split at rest <;> try contradiction
  split at rest <;> try contradiction
  rename_i noLive
  have absent (a : Slot) (inside : a ∈ proc.decl.args) : a.live = false := by
    cases eq : a.live
    · rfl
    · exact (noLive (List.any_eq_true.mpr ⟨a,inside,eq⟩)).elim
  split at rest <;> try contradiction
  simp only [pure_bind] at rest
  obtain ⟨_,_,done_⟩ := Result.bind_ok rest
  cases done_
  refine ⟨rfl,by simp,?_,?_,?_⟩
  · intro i a got
    rw [absent a (List.mem_of_getElem? got)]
    simp [(List.getElem?_eq_some_iff.mp got).1]
  · intro _ a got present
    rw [absent a (List.mem_of_getElem? got)] at present
    contradiction
  · intro _ a got present
    rw [absent a (List.mem_of_getElem? got)] at present
    contradiction

/-- The shipped service runner starts with the checked vacant inputs,
    the graph's byte literals and a configuration-dependent allocator. -/
theorem Completion.service (done : Completion p.declineAssembly q bound)
    (main : p.declineAssembly.findProc? "main" = some q) (entry : (Compiler.Service.entry p.declineAssembly).isOk)
    (enough : bound ≤ 100000) (cfg : RunOptions) : ∃ report, Compiler.Service.run p cfg = .ok report := by
  obtain ⟨⟨_,g⟩,ready⟩ := Runnable.result entry
  cases Option.some.inj (main.symm.trans (Authority.entry_spec ready).root)
  obtain ⟨rfl,typed⟩ := prepare ready
  let policy : RunPolicy := {maxElements := if cfg.allocation then ({} : RunPolicy).maxElements else 0}
  let mem : Memory := {regions := p.declineAssembly.byteData.map ByteArray.mk}
  obtain ⟨out,run,tag,slots,ok,_⟩ := done cfg policy _ mem 100000 typed enough
  dsimp only [policy,mem] at run
  simp only [Compiler.Service.run,ready,run,ok,bind,Except.bind]
  exact ⟨_,rfl⟩

end Vive.Core.Reference.Interleaving.Waiting.Network
