-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Interleaving.Waiting.Network.Fair
import Vive.Core.Reference.Interleaving.Authority.Service

/-! Combine physical operands, protocol authority, scheduler progress
    and a decreasing control budget. The service entry itself supplies
    the vacant frame on which the executable theorem is instantiated. -/
namespace Vive.Core.Reference.Interleaving.Waiting.Network
open Runtime.Service (RunOptions)

def Declared (p : Checked) (q : CheckedProc) (args : Slots) (stop : Machine.Stop) :=
  ∃ tag slots, stop = .returned tag slots ∧ FrameOccupancy.Composition.Outputs p.records q.decl args tag slots

structure Completion (p : Checked) (q : CheckedProc) (bound : Nat) : Prop where
  stock : ∀ (cfg : RunOptions) (policy : RunPolicy) (args : Slots) (mem : Memory) (fuel : Nat),
    FrameOccupancy.Composition.Inputs p.records q.decl args → bound ≤ fuel →
    ∃ out, Scheduler.execute p q args (Runnable.grants q) cfg policy fuel mem = .ok out ∧ Declared p q args out.stop
  recurrent : ∀ (cfg : RunOptions) (policy : RunPolicy) (args : Slots) (mem : Memory) (turn : Nat → Nat),
    FrameOccupancy.Composition.Inputs p.records q.decl args → Recurrent turn →
    let boot := Runnable.boot q args mem
    ∃ n stop held banks w, Schedule.run p cfg policy boot.1 boot.2 ((List.range n).map turn) = .ok (.returned stop held banks,w) ∧
      Declared p q args stop

variable {p : Checked} {q : CheckedProc}

theorem Budget.complete {scope : Hosted.Certificate src p name} {c : Covered p scope.proc}
    (budget : Budget c) (ok : Runnable.Certificate src p scope.proc scope.frame.names)
    (local_ : p.procs.all (·.decl.nativeLeaf.isNone)) : Completion p scope.proc budget.fuel := by
  obtain ⟨answers,accepts⟩ := Runnable.localProviders (driver := Hosted.closed) (names := scope.frame.names) local_
  have outputs {cfg policy args mem ticks stop held banks w} (typed : FrameOccupancy.Composition.Inputs p.records scope.proc.decl args)
      (run : Schedule.run p cfg policy (Runnable.boot scope.proc args mem).1 (Runnable.boot scope.proc args mem).2 ticks =
        .ok (.returned stop held banks,w)) : Declared p scope.proc args stop :=
    (Hosted.prefixes (c := scope) typed answers (Hosted.ordinarySchedule (host := ()) run)).1.returned
  constructor <;> intro cfg policy args mem request typed enough
  all_goals
    have progress := Runnable.ordinary (mem := mem) (cfg := cfg) (policy := policy) (host := ())
      (admit := fun _ _ => true) scope ok typed answers accepts
  · obtain ⟨out,ran⟩ := budget.execute ok progress enough
    obtain ⟨_,_,_,_,run,report⟩ := Schedule.executed_iff.mp ran
    exact ⟨out,ran,by rw [report]; exact outputs typed run⟩
  · obtain ⟨_,_,_,_,_,run⟩ := budget.fair ok progress enough
    exact ⟨_,_,_,_,_,run,outputs typed run⟩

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

theorem entry_inputs (taken : Compiler.Service.entry p = .ok (q,g)) : g = Runnable.grants q ∧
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
  obtain ⟨rfl,typed⟩ := entry_inputs ready
  let policy : RunPolicy := {maxElements := if cfg.allocation then ({} : RunPolicy).maxElements else 0}
  let mem : Memory := {regions := p.declineAssembly.byteData.map ByteArray.mk}
  obtain ⟨out,run,tag,slots,ok,_⟩ := done.stock cfg policy _ mem 100000 typed enough
  dsimp only [policy,mem] at run
  simp only [Compiler.Service.run,ready,run,ok,bind,Except.bind]
  exact ⟨_,rfl⟩

end Vive.Core.Reference.Interleaving.Waiting.Network
