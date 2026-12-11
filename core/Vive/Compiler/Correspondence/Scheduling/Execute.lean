-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Scheduler
import Vive.Compiler.Correspondence.Scheduling.Total
import Vive.Core.Reference.Interleaving.Execute

/-! The built-in runner starts both programs with the same bank
    allocation and original grants. It checks for completion before
    each tick and publishes the same per-bank release receipts. -/
namespace Vive.Compiler.Correspondence.Scheduling
open Core Reference Interleaving

theorem Site.boot (site : Site p scope a b 0 0) :
    Together p scope Eq (Scheduler.boot a args grants m who) (Scheduler.boot b args grants m who) := by
  unfold Scheduler.boot Scheduler.rootBanks
  rw [site.header.locals]
  exact ⟨site.start _ _ _,rfl⟩

private theorem Advance.finish {x y : Result (Scheduler.Task × Scheduler.World)}
    (h : Advance p scope Eq x y) :
    (x >>= Schedule.finish fuel).map output = (y >>= Schedule.finish fuel).map output := by
  have finished : Results (fun a b => output a = output b) (x >>= Schedule.finish fuel) (y >>= Schedule.finish fuel) := by
    apply h.bind
    rintro ⟨_,u⟩ ⟨_,v⟩ ⟨tasks,worlds⟩
    change u = v at worlds
    subst v
    cases tasks <;> rfl
  exact finished.projection output output (fun _ _ h => h)

private theorem TogetherTrace.reports (h : TogetherTrace p scope Eq
    (trace (stock p cfg policy) id t w ticks) (trace (stock q cfg policy) id u v other)) :
    (Schedule.run p cfg policy t w ticks >>= Schedule.finish fuel).map output =
      (Schedule.run q cfg policy u v other >>= Schedule.finish fuel).map output := by
  have results := h.2
  rw [stock_result,stock_result] at results
  exact results.finish

/-- Equality for the actual round-robin runner at every fuel budget,
    including an exhaustion error. Synchronous faults retain their
    unwound state, with source location text erased. -/
theorem execute (cert : Certificate p q root)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    (Scheduler.execute p a args grants cfg policy fuel m).map output =
      (Scheduler.execute q b args grants cfg policy fuel m).map output := by
  rw [Schedule.execute_eq,Schedule.execute_eq]
  have pair := (cert.root one two).boot (args := args) (grants := grants) (m := m) (who := 17)
  exact (pair.1.clock pair.2 (fun _ _ eq => eq) (stock_handlers cert) (List.range fuel)).reports

/-- The semantics of a scheduled call under the supplied ticks,
    including its public receipt. The diagnostic records the budget
    of the execution being replayed. -/
def replay (p : Checked) (a : CheckedProc) (args : Slots) (grants : Runtime.Service.Grants)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (fuel : Nat) (m : Memory) (ticks : List Nat) :=
  let initial := Scheduler.boot a args grants m 17
  Schedule.run p cfg policy initial.1 initial.2 ticks >>= Schedule.finish fuel

/-- The actual linked execution has a source schedule that explains
    its public result, including failed visits and bank receipts.
    Source ticks may repeat or omit the linked tick at an extra jump. -/
theorem execute_replay (cert : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    ∃ ticks, Retimed (List.range fuel) ticks ∧
      (Scheduler.execute q b args grants cfg policy fuel m).map output =
        (replay p a args grants cfg policy fuel m ticks).map output := by
  have pair := (cert.reverse.root two one).boot (args := args) (grants := grants) (m := m) (who := 17)
  obtain ⟨ticks,adapted,trace⟩ := pair.1.history (see := id) (view := id) pair.2 (fun _ _ h => h)
    (stock_handlers (cfg := cfg) (policy := policy) cert.reverse) (List.range fuel)
  rw [Schedule.execute_eq]
  exact ⟨ticks,adapted,trace.reports⟩

/-- A contract for the initial world of the executable loop. -/
def TotalAt (p : Checked) (root : CheckedProc) (args : Slots) (grants : Runtime.Service.Grants)
    (cfg : Runtime.Service.RunOptions) (policy : RunPolicy) (memory : Memory) (post : Postcondition Scheduler.World) :=
  let init := Scheduler.boot root args grants memory 17
  Total (stock p cfg policy) post init.1 init.2

theorem boot_total (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b) :
    TotalAt p a args grants cfg policy m post ↔ TotalAt q b args grants cfg policy m post := by
  have pair := (c.root one two).boot (args := args) (grants := grants) (m := m) (who := 17)
  have back := (c.reverse.root two one).boot (args := args) (grants := grants) (m := m) (who := 17)
  apply total_equivalent
  · exact ⟨pair.1.replay pair.2 (fun _ _ h => h) (stock_handlers c),
      back.1.replay back.2 (fun _ _ h => h) (stock_handlers c.reverse)⟩
  · exact ⟨fun d => pair.1.infinite d pair.2 (stock_handlers c),
      fun d => back.1.infinite d back.2 (stock_handlers c.reverse)⟩

/-- The source contract entails an eventual executable result. The
    same complete receipt is returned at every sufficient budget. -/
theorem TotalAt.executes (total : TotalAt p a args grants cfg policy m post) :
    ∃ count stop held banks w, post (Link.outcome stop) held banks w ∧
      ∀ fuel ≥ count, Scheduler.execute p a args grants cfg policy fuel m = .ok (Scheduler.report stop held banks w) := by
  obtain ⟨n,stop,held,banks,w,ran,valid⟩ := Total.returns total id
  simp only [firstTicks,List.map_id,stock_result] at ran
  have done := Schedule.executed_iff.mpr ⟨stop,held,banks,w,ran,rfl⟩
  exact ⟨n,stop,held,banks,w,valid,fun _ more => Schedule.execute_more done more⟩

/-- Dispatch enters the scheduler when the graph uses scheduled
    capabilities and the callable entry passes its admission check. -/
theorem callable_total (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (scheduled : q.procs.any Capabilities.usesSchedule) (allowed : Capabilities.checkCallable q = .ok ())
    {post : Option (Bool × Slots) → Memory → Prop}
    (contract : TotalAt p a args (Runtime.Service.Grants.ofEntry a.decl.capabilities.entry.model)
      {} policy m (fun result _ _ w => post result w.memory)) :
    ∃ count stop memory, post (Link.outcome stop) memory ∧
      ∀ fuel ≥ count, Scheduler.callable q b args policy fuel m = .ok (stop,memory) := by
  rw [(c.root one two).header.capabilities] at contract
  obtain ⟨n,stop,held,banks,w,valid,run⟩ := ((boot_total c one two).mp contract).executes
  refine ⟨n,stop,w.memory,valid,?_⟩
  intro fuel more
  simp only [Scheduler.callable,Scheduler.Engine.run,scheduled,Capabilities.checkCallableRoot_valid allowed,Bool.not_true,Bool.false_eq_true,if_false,pure_bind]
  rw [run fuel more]
  rfl

/-- The successful result of an actual scheduled call has a witness
    run of the source workers from the source entry's own grants. -/
theorem callable_replay (c : Certificate p q root mode)
    (one : p.findProc? root = some a) (two : q.findProc? root = some b)
    (scheduled : q.procs.any Capabilities.usesSchedule)
    (done : Scheduler.callable q b args policy fuel m = .ok (stop,memory)) :
    let initial := Scheduler.boot a args (Runtime.Service.Grants.ofEntry a.decl.capabilities.entry.model) m 17
    ∃ ticks original held banks w, Retimed (List.range fuel) ticks ∧
      Schedule.run p {} policy initial.1 initial.2 ticks = .ok (.returned original held banks,w) ∧
        Link.outcome original = Link.outcome stop ∧ w.memory = memory := by
  simp only [Scheduler.callable,scheduled,Bool.not_true,Bool.false_eq_true,if_false,pure_bind] at done
  obtain ⟨_,_,ran⟩ := Result.bind_ok done
  obtain ⟨out,executed,reported⟩ := Result.bind_ok ran
  cases reported
  let grants := Runtime.Service.Grants.ofEntry b.decl.capabilities.entry.model
  obtain ⟨ticks,adapted,eq⟩ := execute_replay (args := args) (m := m) (grants := grants) (cfg := {})
    (policy := policy) (fuel := fuel) c one two
  rw [executed] at eq
  cases fromSource : replay p a args grants {} policy fuel m ticks with
  | error _ => rw [fromSource] at eq; contradiction
  | ok source =>
    rw [fromSource] at eq
    have same : output out = output source := Except.ok.inj eq
    obtain ⟨⟨task,w⟩,steps,ended⟩ := Result.bind_ok fromSource
    cases task <;> cases ended
    rw [(c.root one two).header.capabilities]
    exact ⟨ticks,_,_,_,w,adapted,steps,congrArg Output.outcome same.symm,congrArg Output.memory same.symm⟩

end Vive.Compiler.Correspondence.Scheduling
